"""Sharpen the 18 weakest hot36 Neumann boxes with an integer factor and residual."""
import argparse
import hashlib
from math import isqrt
from pathlib import Path

import numpy as np


FIELD_HASH = "6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29"
FLOOR_HASH = "49ce1dee48b3ab2f0c4210fd64d4ab27ef41ac145eccfee943cc8ceacd8c97da"
MATRIX_SCALE = 1 << 54
SHIFT = 45747 << 34
DIM = 243


def round_ratio(numerator, denominator):
    return (2 * numerator + denominator) // (2 * denominator)


def forward_block(quaternion):
    """Round the exactly normalized -Ad(q)/2 in units of 2^-54."""
    parts = [float(value).as_integer_ratio() for value in quaternion]
    scale = max(den for _, den in parts)
    w, x, y, z = [num * (scale // den) for num, den in parts]
    den = w*w + x*x + y*y + z*z
    if not den:
        raise ValueError("Zero quaternion")
    entries = (
        den - 2*(y*y + z*z), 2*(x*y - w*z), 2*(x*z + w*y),
        2*(x*y + w*z), den - 2*(x*x + z*z), 2*(y*z - w*x),
        2*(x*z - w*y), 2*(y*z + w*x), den - 2*(x*x + y*y),
    )
    return np.array([round_ratio(-MATRIX_SCALE*p, 2*den) for p in entries],
                    dtype=np.int64).reshape(3, 3)


def shifted_matrix(field, block):
    root = [(3 * (block // 12**axis % 12) - 1) % 36 for axis in range(4)]
    matrix = np.zeros((DIM, DIM), dtype=np.int64)
    for i in range(81):
        local = [i // 3**axis % 3 for axis in range(4)]
        site = sum(((r+k) % 36) * 36**axis for axis, (r,k) in enumerate(zip(root, local)))
        tail = slice(3*i, 3*i+3)
        for axis, value in enumerate(local):
            if value == 2:
                continue
            j = i + 3**axis
            head = slice(3*j, 3*j+3)
            matrix[tail, head] = forward_block(field[site, axis])
            matrix[head, tail] = matrix[tail, head].T
            for color in range(3):
                matrix[3*i+color, 3*i+color] += MATRIX_SCALE // 2
                matrix[3*j+color, 3*j+color] += MATRIX_SCALE // 2
    matrix.flat[::DIM+1] -= SHIFT
    return matrix


def residual_bound(matrix):
    """A band factor in units of 2^-27 and an exact integer row-sum check."""
    factor = np.zeros_like(matrix)
    for i in range(DIM):
        first = max(0, i-83)
        for j in range(first, i+1):
            remainder = int(matrix[i,j]) - int(factor[i,first:j] @ factor[j,first:j])
            if i == j:
                if remainder <= 0:
                    raise ArithmeticError("Nonpositive integer factor pivot")
                factor[i,i] = isqrt(remainder)
            else:
                factor[i,j] = round_ratio(remainder, int(factor[j,j]))

    # This bound covers every partial absolute dot product and the subtraction.
    row_bound = max(sum(abs(int(x)) for x in row) for row in factor)
    entry_bound = max(abs(int(x)) for x in factor.flat)
    matrix_bound = max(abs(int(x)) for x in matrix.flat)
    if row_bound * entry_bound + matrix_bound >= 2**63:
        raise OverflowError("Integer matrix product exceeds the signed range")
    residual = matrix - factor @ factor.T
    # 243 rounded matrix entries per row, each with error at most half a unit.
    return 122 + max(sum(abs(int(x)) for x in row) for row in residual)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("links", type=Path)
    cli.add_argument("spatial_time_floors", type=Path)
    args = cli.parse_args()
    with args.links.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != FIELD_HASH:
            raise ValueError("Wrong saved fine field")
    raw = args.spatial_time_floors.read_bytes()
    if hashlib.sha256(raw).hexdigest() != FLOOR_HASH:
        raise ValueError("Wrong four-dimensional box receipt")
    floors = [int(v) for v in raw.splitlines()]
    if len(floors) != 12**4:
        raise ValueError("Wrong box count")
    field = np.memmap(args.links, dtype="<f8", mode="r", shape=(36**4, 4, 4))
    weak = [i for i,floor in enumerate(floors) if floor <= 45746]
    if len(weak) != 18:
        raise ValueError("Wrong number of boxes requiring a sharper bound")
    worst, worst_box = max((residual_bound(shifted_matrix(field, i)), i) for i in weak)
    if SHIFT - worst <= (45746 << 34):
        raise ArithmeticError("The proposed lower bound failed")
    print(f"Verified {len(weak)} weak boxes. Largest row bound {worst} at box {worst_box}.")
    print("All 20736 box minima exceed 22873/524288.")


if __name__ == "__main__":
    main()
