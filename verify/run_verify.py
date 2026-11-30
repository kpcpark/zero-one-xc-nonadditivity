"""
Standalone verification runner for ZeroOneXCNonadditivity.
Executes exact symbolic / rational / LP checks in `zero_one_xc_verify.py`
and exits non-zero if any check fails.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import zero_one_xc_verify as zv


def main() -> int:
    summary = zv.run_all_zero_one_xc_verifications(seed=zv.SEED)
    print(
        json.dumps(
            {
                "seed": summary["seed"],
                "all_passed": summary["all_passed"],
                "exact_zero_error": summary["exact_zero_error"],
                "max_abs_error": summary["max_abs_error"],
                "theorem_a3_L8000": summary["section_3_prop9_a3"]["theorem_a3_L8000"],
                "Delta52_sq_bounds": summary["section_5_part_b_beta"]["Delta52_sq_bounds"],
            },
            indent=2,
        )
    )
    if not (summary["all_passed"] and summary["exact_zero_error"] and summary["max_abs_error"] == "0"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
