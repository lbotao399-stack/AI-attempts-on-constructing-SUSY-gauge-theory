"""Verify and exactly sum the partition of the thermal coefficient into interval integrals."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import math


ORIGINAL = "94f515bac9f93351db265414e6bcfe5ea6bb2e9994be09bc445ddabc5d0c8721"
TILED = "badc00517fc6ecf2c95de72b4ff134829dd11aa2d8dbdef4c93e954401b2fb0b"


def read_receipt(path, cutoff, allowed_sources):
    with path.open() as stream:
        header = stream.readline().split()
        if len(header) != 3 or header[0] != "job" or header[2] not in allowed_sources:
            raise ValueError(f"Unexpected source or job header in {path}")
        source = header[2]
        seen = False
        for line in stream:
            fields = line.split()
            if len(fields) not in (5, 7) or (len(fields) == 7 and source == ORIGINAL):
                raise ValueError(f"Unexpected row format in {path}")
            mesh, k, radial = map(int, fields[:3])
            start, end = map(int, fields[5:]) if len(fields) == 7 else (0, mesh)
            if (k != cutoff or not 1 <= mesh <= (256 if source == ORIGINAL else 1024)
                    or mesh & (mesh - 1) or not 0 <= radial < mesh or not 0 <= start < end <= mesh):
                raise ValueError(f"Invalid mesh cell in {path}")
            low, high = map(float.fromhex, fields[3:5])
            if not (0 <= low <= high and math.isfinite(high)):
                raise ValueError(f"Invalid interval in {path}")
            yield mesh, radial, start, end, Fraction(low), Fraction(high)
            seen = True
        if not seen:
            raise ValueError(f"Empty receipt {path}")


def sum_bounds(pairs):
    pairs = list(pairs)
    return tuple(sum(pair[t] for pair in pairs) for t in range(2))


def radial_slabs(paths, cutoff, sources):
    tiles = defaultdict(list)
    for path in paths:
        for mesh, radial, start, end, low, high in read_receipt(path, cutoff, sources):
            tiles[mesh, radial].append((start, end, low, high))
    levels = defaultdict(dict)
    for (mesh, radial), row in tiles.items():
        cursor = 0
        for start, end, _, _ in sorted(row):
            if start != cursor:
                raise ValueError(f"Gap or overlap in transverse partition at {mesh}, {radial}")
            cursor = end
        if cursor != mesh:
            raise ValueError("Incomplete transverse partition")
        levels[mesh][radial] = sum_bounds((low, high) for _, _, low, high in row)
    return levels


def combined_enclosure(paths, mesh, cutoff, sources):
    levels = radial_slabs(paths, cutoff, sources)
    if not levels or min(levels) != mesh or set(levels[mesh]) != set(range(mesh)):
        raise ValueError("Incomplete base radial partition or incorrect base mesh")
    active = {(mesh, radial): value for radial, value in levels.pop(mesh).items()}
    lo, hi = sum_bounds(active.values())
    for finer, values in sorted(levels.items()):
        refined = {}
        used = set()
        for (coarser, radial), old in active.items():
            factor = finer // coarser
            children = range(radial * factor, (radial + 1) * factor)
            present = set(children).intersection(values)
            if not present:
                refined[coarser, radial] = old
                continue
            if len(present) != factor:
                raise ValueError("Incomplete refinement of a radial slab")
            for child in children:
                refined[finer, child] = values[child]
            used.update(present)
        if used != set(values):
            raise ValueError("Unexpected refinement coverage")
        active = refined
        refined_lo, refined_hi = sum_bounds(active.values())
        lo, hi = max(lo, refined_lo), min(hi, refined_hi)
        if lo > hi:
            raise ValueError("Independent enclosures are disjoint")
    return lo, hi


def enclosure(path, mesh, cutoff, source_digest):
    return combined_enclosure([path], mesh, cutoff, {source_digest})


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path, nargs="?", default=folder / "thermal_m256.rows")
    parser.add_argument("--mesh", type=int, default=256)
    parser.add_argument("--cutoff", type=int, default=3)
    parser.add_argument("--source-digest", action="append")
    parser.add_argument("--refinement", type=Path, action="append", default=[])
    args = parser.parse_args()
    paths = [args.results] + args.refinement
    lo, hi = combined_enclosure(paths, args.mesh, args.cutoff, set(args.source_digest or (ORIGINAL, TILED)))
    for path in paths:
        print("SHA256", hashlib.sha256(path.read_bytes()).hexdigest(), path.name)
    print(lo, "<= I <=", hi)
