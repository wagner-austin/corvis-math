"""Whole-statement grammars: a reading accounts for every word of a statement, or there is none.

A phrase found inside a longer statement says nothing about the words around it, and those words
can change the question: a negation, an aside about another problem, an added hypothesis, or
"the converse". So every grammar here must match the entire statement (after runs of whitespace
are collapsed) as one canonical sentence. A statement that no grammar matches whole has no
reading, and its encoder refuses it.

Each grammar admits only the polarity, quantifier and direction its solver contract certifies:
existence of a witness for the two finite searches, the forward implication for two magma laws,
and the law-to-group-axiom direction (refutation only) for the Higman-Neumann characterization.
The two equational catalog sentences are the exact text `catalog/plugins_archives.py` writes.
"""

from __future__ import annotations

import re
from dataclasses import dataclass


@dataclass(frozen=True)
class RamseyK3Reading:
    """There exists a 2-coloring of the edges of K_n with no monochromatic K_3."""

    n: int


@dataclass(frozen=True)
class MonotoneApFreeReading:
    """There exists a permutation of {1..n} containing no monotone 3-term arithmetic progression."""

    n: int


@dataclass(frozen=True)
class MagmaImplicationReading:
    """Does every magma satisfying law `lhs` also satisfy law `rhs` (this direction only)."""

    lhs: str
    rhs: str


@dataclass(frozen=True)
class GroupDivisionLawReading:
    """Does magma law `law` characterize groups with division (read as law => E_HN, refutable)."""

    law: str


MagmaReading = MagmaImplicationReading | GroupDivisionLawReading

# An existence sentence is an instruction ending "." or a question ending "?"; `_existence`
# holds the two halves together so "Find ... ?" and "Is there ... ." have no reading.
_LEAD = r"(?P<lead>Find|Is there|Does there exist) "
_END = r"(?P<end>[.?])"
_RAMSEY_K3 = re.compile(
    rf"{_LEAD}a 2-coloring of K_(?P<n>\d{{1,2}}) avoiding monochromatic K_3{_END}"
)
_MONOTONE_AP = r"monotone 3-term (?:AP|arithmetic progression)"
_MONOTONE_AP_FREE = re.compile(
    rf"{_LEAD}a permutation (?:of \{{1\.\.(?P<n>\d{{1,2}})\}} avoiding every {_MONOTONE_AP}"
    rf"|avoiding a {_MONOTONE_AP} in permutations of \{{1\.\.(?P<m>\d{{1,2}})\}}){_END}"
)

_LAW = r"[A-Za-z0-9_ ()=*◇]+"
_CATALOG_IMPLICATION = re.compile(
    rf"Does magma law Equation\d+ \((?P<lhs>{_LAW})\) imply Equation\d+ \((?P<rhs>{_LAW})\)\?"
    r"(?: Finite magma counterexample or equational proof required\.)?"
)
_PROSE_IMPLICATION = re.compile(
    rf"Does magma law \((?P<lhs>{_LAW})\) imply \((?P<rhs>{_LAW})\)\?"
    rf"|Decide whether magma law \((?P<lhs2>{_LAW})\) implies \((?P<rhs2>{_LAW})\)\."
)
_GROUP_DIVISION = re.compile(
    rf"Determine whether magma law (?P<law>{_LAW}) characterizes finite/infinite groups "
    r"with division \(class=[A-Za-z0-9_-]+\)\."
)


def normalize_statement(statement: str) -> str:
    """Collapse every run of whitespace to one space and trim both ends."""
    return " ".join(statement.split())


def _one_term(law: str) -> str | None:
    """The law, with `◇` written `*`, if its parentheses balance; else the match was not one law."""
    depth = 0
    for char in law:
        depth += (char == "(") - (char == ")")
        if depth < 0:
            return None
    return law.replace("◇", "*").strip() if depth == 0 else None


def _existence(grammar: re.Pattern[str], statement: str) -> re.Match[str] | None:
    match = grammar.fullmatch(normalize_statement(statement))
    if match is None or (match.group("lead") == "Find") != (match.group("end") == "."):
        return None
    return match


def read_ramsey_k3(statement: str) -> RamseyK3Reading | None:
    """Read the whole statement as the K_3-free 2-coloring existence question, or not at all."""
    match = _existence(_RAMSEY_K3, statement)
    return None if match is None else RamseyK3Reading(n=int(match.group("n")))


def read_monotone_ap_free(statement: str) -> MonotoneApFreeReading | None:
    """Read the whole statement as the monotone-3-AP-free permutation existence question."""
    match = _existence(_MONOTONE_AP_FREE, statement)
    if match is None:
        return None
    return MonotoneApFreeReading(n=int(match.group("n") or match.group("m")))


def read_magma_statement(statement: str) -> MagmaReading | None:
    """Read the whole statement as one forward magma-law implication or one HN law question."""
    text = normalize_statement(statement)
    group = _GROUP_DIVISION.fullmatch(text)
    if group is not None:
        law = _one_term(group.group("law"))
        return None if law is None else GroupDivisionLawReading(law=law)
    pair = _CATALOG_IMPLICATION.fullmatch(text)
    if pair is not None:
        lhs, rhs = _one_term(pair.group("lhs")), _one_term(pair.group("rhs"))
    else:
        prose = _PROSE_IMPLICATION.fullmatch(text)
        if prose is None:
            return None
        lhs = _one_term(prose.group("lhs") or prose.group("lhs2"))
        rhs = _one_term(prose.group("rhs") or prose.group("rhs2"))
    if lhs is None or rhs is None:
        return None
    return MagmaImplicationReading(lhs=lhs, rhs=rhs)
