"""Certify all 256 Neumann cells from the spatial boxes of one period-36 field."""
import argparse
from fractions import Fraction
import hashlib
import json
import lzma
from pathlib import Path

SCALE = 1 << 20


def positive(potential, shift):
    """Leading minors of the shifted open time chain in units of 1/SCALE."""
    before, previous = 0, 1
    for i, value in enumerate(potential):
        neighbors = 1 if i in (0, len(potential) - 1) else 2
        diagonal = value - shift + neighbors * (SCALE // 2)
        minor = diagonal * previous - (SCALE // 2)**2 * before
        if minor <= 0:
            return False
        before, previous = previous, minor
    return True


def bound(potential):
    # A constant trial gives the arithmetic mean as an upper bound.
    lo, hi = min(potential) - 1, sum(potential) // len(potential) + 1
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if positive(potential, mid):
            lo = mid
        else:
            hi = mid
    return lo


def summarize(path):
    raw = path.read_bytes()
    if path.suffix == ".xz":
        raw = lzma.decompress(raw)
    floors = list(map(int, raw.splitlines()))
    if len(floors) != 36 * 12**3 or not all(0 <= x <= SCALE // 4 for x in floors):
        raise ValueError("Invalid spatial box array")
    cells = [SCALE] * 4**4
    for col in range(12**3):
        x, y, z = col % 12, col // 12 % 12, col // 144
        for t in range(4):
            start = 36 * col + 9 * t
            site = t + 4 * (x // 3 + 4 * (y // 3 + 4 * (z // 3)))
            cells[site] = min(cells[site], bound(floors[start:start+9]))
    least = min(cells)
    h = Fraction(least, SCALE) - Fraction(1, 2592)
    if h <= 0:
        raise ArithmeticError("Fine field failed the negative-mass test")
    return dict(spatial_floors_sha256=hashlib.sha256(raw).hexdigest(),
                spatial_boxes=len(floors), temporal_neumann_columns=4*12**3,
                cells=len(cells), least_spatial_units=min(floors), scale=SCALE,
                weakest_cell=cells.index(least), cell_floors_units=cells,
                fine_neumann_lower=str(Fraction(least, SCALE)), mass="-1/2592",
                second_lift_lower=str(3*h/(1+h)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spatial_floors", type=Path)
    print(json.dumps(summarize(parser.parse_args().spatial_floors), indent=2))
