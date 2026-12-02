"""Exact compact-holonomy completion of the frozen full thermal comparator.

The dependency is the previously reviewed all-mode rational verifier.  This
file changes only its spatial-zero covariance to the original compact
Laplace covariance: electric 2/3, magnetic opposite-spin 1/3.  It never
changes a source time, a nonzero mode, or an independent-history product.
"""

import argparse
import hashlib
import json
from pathlib import Path
import runpy


def load_source(source_dir):
    path = source_dir / "verify_wide_negative_thermal.py"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        "aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25"
    )
    return runpy.run_path(str(path))


def compact_rows(period, source):
    rows = source["full_thermal_rows"](period)
    interval = source["Interval"]
    fraction = source["Fraction"]
    mass_shift = interval(fraction(1, 2))
    zero = [3 * mass_shift ** (length - 1) /
            (period * (1 + mass_shift ** period))
            for length in (period // 3, 2 * period // 3)]
    slope = [-fraction(3, 4) * zero[0], fraction(3, 4) * zero[1]]
    for spin in (0, 1):
        rows[spin][0] += (zero[1-spin] - zero[spin]) / 3
        rows[spin][1] += (slope[1-spin] - slope[spin]) / 3
        rows[spin][2] -= slope[spin] / 3
    return rows


def verify_period(period, source):
    fraction = source["Fraction"]
    rows = compact_rows(period, source)
    assert all(row[0].lo > 0 for row in rows)
    matrix = [[row[1]/row[0], row[2]/row[0]] for row in rows]
    determinant = matrix[0][0]*matrix[1][1] - matrix[1][0]*matrix[0][1]
    norm_squared = sum(value*value for row in matrix for value in row)
    denominator = -(matrix[1][1] + matrix[0][1])
    assert determinant.upper() < fraction(-1, 2)
    assert norm_squared.upper() < 4
    assert denominator.lower() > fraction(3, 4)
    return {"N": period, "mass": "-1/2", "compact_holonomy": True,
            "P_over_2pp": determinant.decimal_enclosure(),
            "delta_over_2pp": denominator.decimal_enclosure(),
            "matrix_frobenius_squared": norm_squared.decimal_enclosure(),
            "normalized_matrix_smallest_singular_value_gt": "1/4"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-dir", type=Path,
                        default=Path(__file__).resolve().parent)
    parser.add_argument("--period", type=int, nargs="*")
    args = parser.parse_args()
    source = load_source(args.source_dir)
    print(json.dumps({"unchanged_nonzero_mode_analytic_constants":
                      source["verify_analytic_constants"]()}), flush=True)
    for period in args.period if args.period else range(36, 96, 3):
        print(json.dumps(verify_period(period, source)), flush=True)
