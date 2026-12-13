"""PlanLean — Lean-inspired formal architectural floor-plan verification engine."""

from .checker import (
    Counterexample,
    LevelModel,
    PlanLeanSpec,
    TheoremResult,
    TheoremSpec,
    WaiverSpec,
    parse_planlean,
    run_verification,
)

__version__ = "1.0.0"

__all__ = [
    "Counterexample",
    "LevelModel",
    "PlanLeanSpec",
    "TheoremResult",
    "TheoremSpec",
    "WaiverSpec",
    "parse_planlean",
    "run_verification",
]
