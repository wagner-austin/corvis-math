"""The canonical solver declaration: one entry per solver, pairing its producer with its replay.

Adding a solver is one new module (producer, replay) plus one entry here. Dispatch, the public
`solvers` catalog, consumer receipt replay and the bounded replay subprocess all read this one
declaration.
"""

from __future__ import annotations

from math_engine.solvers.exact_lp_cert import ExactRationalLpSolverPlugin
from math_engine.solvers.exact_sdp_cert import ExactRationalSdpSolverPlugin
from math_engine.solvers.graph_nauty import GraphNautySolverPlugin
from math_engine.solvers.graph_sms import GraphSmsSolverPlugin
from math_engine.solvers.native_runner import NativeCppSolverPlugin
from math_engine.solvers.receipt_verify_exact import (
    LP_RECEIPT_REPLAY,
    NATIVE_RECEIPT_REPLAY,
    SYMBOLIC_RECEIPT_REPLAY,
)
from math_engine.solvers.receipt_verify_formal import (
    SAT_DRAT_RECEIPT_REPLAY,
)
from math_engine.solvers.receipt_verify_phase5c import SDP_RECEIPT_REPLAY
from math_engine.solvers.receipt_verify_workers import (
    GRAPH_NAUTY_RECEIPT_REPLAY,
    GRAPH_SMS_RECEIPT_REPLAY,
)
from math_engine.solvers.registration import SolverRegistration, SolverRegistry
from math_engine.solvers.sat_drat import SatDratSolverPlugin
from math_engine.solvers.symbolic_elim import SymbolicElimSolverPlugin


def build_default_solver_registry() -> SolverRegistry:
    """Build the registry of every built-in solver from the canonical declaration."""
    return SolverRegistry(
        (
            SolverRegistration(SatDratSolverPlugin(), SAT_DRAT_RECEIPT_REPLAY),
            SolverRegistration(ExactRationalLpSolverPlugin(), LP_RECEIPT_REPLAY),
            SolverRegistration(SymbolicElimSolverPlugin(), SYMBOLIC_RECEIPT_REPLAY),
            SolverRegistration(NativeCppSolverPlugin(), NATIVE_RECEIPT_REPLAY),
            SolverRegistration(GraphNautySolverPlugin(), GRAPH_NAUTY_RECEIPT_REPLAY),
            SolverRegistration(GraphSmsSolverPlugin(), GRAPH_SMS_RECEIPT_REPLAY),
            SolverRegistration(ExactRationalSdpSolverPlugin(), SDP_RECEIPT_REPLAY),
        )
    )
