"""Stdlib-only Lean 4 comment/string lexical stripper for statement extraction helpers.

The native frontend uses this module's invisible-character pre-filter.
Other guards, including `model_whole_proof_parse`, also check this module's lexical masks.
It provides positional masks and literal-preserving projections for statement extraction
and benchmark inputs; it does not replace Lean parsing or kernel verification.
"""

from __future__ import annotations

import re
import unicodedata
from typing import Final

_IDENT_CHAR_RE: Final[re.Pattern[str]] = re.compile(r"[A-Za-z0-9_?!']")
_RAW_IDENT_PREV_RE: Final[re.Pattern[str]] = re.compile(r"[A-Za-z0-9_']")


def scan_invisible_and_control_chars(source: str) -> list[tuple[str, str, int, str]]:
    """Refuse invisible and control characters independently of the source's grammar."""
    matches: list[tuple[str, str, int, str]] = []
    line = 1
    for char in source:
        if char == "\n":
            line += 1
        elif char not in {"\r", "\t"} and unicodedata.category(char) in {
            "Cf", "Cc", "Cs", "Co", "Cn",
        }:
            matches.append(
                ("FORBIDDEN_INVISIBLE_CHAR", "invisible_char", line, f"U+{ord(char):04X}")
            )
    return matches


def _match_char_literal_end(source: str, start: int) -> int | None:
    """Return end index if `source[start]` opens a Lean char literal, else None."""
    n = len(source)
    if start > 0 and _IDENT_CHAR_RE.fullmatch(source[start - 1]) is not None:
        return None
    if start + 1 >= n or source[start + 1] in {"\n", "'"}:
        return None
    if source[start + 1] == "\\":
        if start + 2 >= n:
            return None
        esc = source[start + 2]
        if esc == "x":
            if start + 5 < n and source[start + 5] == "'":
                return start + 6
            return None
        if esc == "u":
            if start + 3 < n and source[start + 3] == "{":
                close_brace = source.find("}", start + 4)
                if close_brace != -1 and close_brace + 1 < n and source[close_brace + 1] == "'":
                    return close_brace + 2
                return None
            if start + 7 < n and source[start + 7] == "'":
                return start + 8
            return None
        if start + 3 < n and source[start + 3] == "'":
            return start + 4
        return None
    if start + 2 < n and source[start + 2] == "'":
        return start + 3
    return None


def _match_raw_string_opener(source: str, start: int) -> tuple[int, int] | None:
    """If `source[start]` (`r`) opens `r#*"` raw string, return `(hash_count, body_start)`."""
    n = len(source)
    if start > 0 and _RAW_IDENT_PREV_RE.fullmatch(source[start - 1]) is not None:
        return None
    j = start + 1
    while j < n and source[j] == "#":
        j += 1
    if j < n and source[j] == '"':
        return j - (start + 1), j + 1
    return None


def _match_interp_string_opener(
    source: str, start: int,
) -> tuple[int, int, tuple[tuple[int, int], ...]] | None:
    """Recognize interpolation after Lean token whitespace, including nested comments."""
    n = len(source)
    j = start + 1
    comments: list[tuple[int, int]] = []
    while j < n:
        if source[j].isspace():
            j += 1
        elif source.startswith("--", j):
            end = source.find("\n", j + 2)
            end = n if end < 0 else end
            comments.append((j, end))
            j = end
        elif source.startswith("/-", j):
            begin = j
            j += 2
            depth = 1
            while j < n and depth:
                if source.startswith("/-", j):
                    depth += 1
                    j += 2
                elif source.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            if depth:
                return None
            comments.append((begin, j))
        else:
            break
    hash_start = j
    while j < n and source[j] == "#":
        j += 1
    if j < n and source[j] == '"':
        return j - hash_start, j + 1, tuple(comments)
    return None


def _scan_raw_string(source: str, body_start: int, hash_count: int, out: list[str]) -> int:
    n = len(source)
    i = body_start
    closing = '"' + ("#" * hash_count)
    close_len = len(closing)
    while i < n:
        if source.startswith(closing, i):
            out.append(" " * close_len)
            return i + close_len
        out.append("\n" if source[i] == "\n" else " ")
        i += 1
    return n


def _scan_plain_string(
    source: str, body_start: int, out: list[str], escaped_newlines: list[int] | None
) -> int:
    n = len(source)
    i = body_start
    while i < n:
        ch = source[i]
        if ch == "\\" and i + 1 < n:
            nxt = source[i + 1]
            out.append(" \n" if nxt == "\n" else "  ")
            if nxt == "\n" and escaped_newlines is not None:
                escaped_newlines.append(i)
            i += 2
        elif ch == '"':
            out.append(" ")
            return i + 1
        elif ch == "\n":
            out.append("\n")
            i += 1
        else:
            out.append(" ")
            i += 1
    return n


def _scan_interp_string(
    source: str,
    body_start: int,
    hash_count: int,
    out: list[str],
    comment_spans: list[tuple[int, int]] | None,
    literal_spans: list[tuple[int, int]],
    escaped_newlines: list[int] | None,
) -> int:
    n = len(source)
    i = body_start
    closing = '"' + ("#" * hash_count)
    close_len = len(closing)
    literal_start = body_start
    while i < n:
        if source.startswith(closing, i):
            out.append(" " * close_len)
            literal_spans.append((literal_start, i + close_len))
            return i + close_len
        ch = source[i]
        if hash_count == 0 and ch == "\\" and i + 1 < n:
            nxt = source[i + 1]
            out.append(" \n" if nxt == "\n" else "  ")
            if nxt == "\n" and escaped_newlines is not None:
                escaped_newlines.append(i)
            i += 2
            continue
        if ch == "{":
            literal_spans.append((literal_start, i + 1))
            out.append("{")
            i = _scan_lean_segment(
                source,
                i + 1,
                out,
                stop_on_close_brace=True,
                comment_spans=comment_spans,
                literal_spans=literal_spans,
                escaped_newlines=escaped_newlines,
            )
            literal_start = i
            continue
        out.append("\n" if ch == "\n" else " ")
        i += 1
    literal_spans.append((literal_start, n))
    return n


def _scan_lean_segment(
    source: str,
    start: int,
    out: list[str],
    *,
    stop_on_close_brace: bool,
    comment_spans: list[tuple[int, int]] | None = None,
    literal_spans: list[tuple[int, int]] | None = None,
    escaped_newlines: list[int] | None = None,
) -> int:
    if literal_spans is None:
        literal_spans = []
    n = len(source)
    i = start
    brace_depth = 0

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if stop_on_close_brace:
            if ch == "{":
                brace_depth += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                out.append(ch)
                if brace_depth == 0:
                    return i + 1
                brace_depth -= 1
                i += 1
                continue

        if ch == "-" and nxt == "-":
            comment_start = i
            out.append("  ")
            i += 2
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            if comment_spans is not None:
                comment_spans.append((comment_start, i))
            continue

        if ch == "/" and nxt == "-":
            comment_start = i
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                elif source[i] == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            if comment_spans is not None:
                if depth:
                    raise ValueError("Unterminated Lean block comment")
                comment_spans.append((comment_start, i))
            continue

        if ch == "«":
            close_g = source.find("»", i + 1)
            if close_g == -1:
                literal_spans.append((i, n))
                out.append(source[i:])
                return n
            literal_spans.append((i, close_g + 1))
            out.append(source[i : close_g + 1])
            i = close_g + 1
            continue

        if ch == "'":
            char_end = _match_char_literal_end(source, i)
            if char_end is not None:
                literal_spans.append((i, char_end))
                out.append(" " * (char_end - i))
                i = char_end
                continue

        if ch == "!":
            interp = _match_interp_string_opener(source, i)
            if interp is not None:
                hcount, body_start, opener_comments = interp
                if comment_spans is not None:
                    comment_spans.extend(opener_comments)
                literal_spans.append((i, body_start))
                out.append("".join("\n" if c == "\n" else " " for c in source[i:body_start]))
                i = _scan_interp_string(
                    source, body_start, hcount, out, comment_spans, literal_spans,
                    escaped_newlines,
                )
                continue

        if ch == "r":
            raw_str = _match_raw_string_opener(source, i)
            if raw_str is not None:
                hcount, body_start = raw_str
                out.append(" " * (body_start - i))
                end = _scan_raw_string(source, body_start, hcount, out)
                literal_spans.append((i, end))
                i = end
                continue

        if ch == '"':
            out.append(" ")
            end = _scan_plain_string(source, i + 1, out, escaped_newlines)
            literal_spans.append((i, end))
            i = end
            continue

        out.append(ch)
        i += 1

    return n


def strip_lean_comments_and_strings(
    source: str, *, escaped_newlines: list[int] | None = None
) -> str:
    """Mask non-code positionally; optionally append escaped string newline offsets.

    Each reported offset points to the backslash consumed with a following newline
    in a plain or un-hashed interpolated string, including nested expressions.
    Raw strings, comments and escaped backslashes do not report continuations.
    """
    out: list[str] = []
    _scan_lean_segment(
        source, 0, out, stop_on_close_brace=False, escaped_newlines=escaped_newlines
    )
    return "".join(out)


def strip_lean_comments(source: str, *, preserve_offsets: bool = True) -> str:
    """Remove comments; optionally normalize comment layout without altering literals."""
    spans: list[tuple[int, int]] = []
    _scan_lean_segment(source, 0, [], stop_on_close_brace=False, comment_spans=spans)
    if not preserve_offsets:
        return _normalize_layout(_remove_comment_lines(source, spans))
    result = list(source)
    for start, end in reversed(spans):
        comment = source[start:end]
        result[start:end] = ["\n" if ch == "\n" else " " for ch in comment]
    return "".join(result)


def _remove_comment_lines(source: str, spans: list[tuple[int, int]]) -> str:
    masked = [False] * len(source)
    deleted = [False] * len(source)
    starts = {start for start, _end in spans}
    for start, end in spans:
        masked[start:end] = [True] * (end - start)
    offset = 0
    for line in source.splitlines(keepends=True):
        end = offset + len(line)
        if any(masked[offset:end]) and all(
            ch.isspace() or masked[index] for index, ch in enumerate(line, offset)
        ):
            deleted[offset:end] = [True] * len(line)
        offset = end
    out: list[str] = []
    for index, char in enumerate(source):
        if deleted[index]:
            continue
        if not masked[index]:
            out.append(char)
        elif index in starts:
            out.append(" ")
        elif char == "\n":
            out.append("\n")
    return "".join(out)


def _normalize_layout(source: str) -> str:
    literal_spans: list[tuple[int, int]] = []
    _scan_lean_segment(source, 0, [], stop_on_close_brace=False, literal_spans=literal_spans)
    protected = [False] * len(source)
    for start, end in literal_spans:
        protected[start:end] = [True] * (end - start)
    out: list[str] = []
    offset = 0
    previous_blank = False
    for line in source.splitlines(keepends=True):
        next_offset = offset + len(line)
        newline = "\n" if line.endswith("\n") else ""
        end = next_offset - len(newline)
        while end > offset and source[end - 1] in " \t\r" and not protected[end - 1]:
            end -= 1
        blank = not source[offset:end].strip() and not any(protected[offset:next_offset])
        if not (blank and previous_blank):
            out.append(source[offset:end] + newline)
        previous_blank = blank
        offset = next_offset
    return "".join(out)
