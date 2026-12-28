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


def normalize_statement(statement: str) -> str:
    """Collapse every run of whitespace to one space and trim both ends."""
    return " ".join(statement.split())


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
