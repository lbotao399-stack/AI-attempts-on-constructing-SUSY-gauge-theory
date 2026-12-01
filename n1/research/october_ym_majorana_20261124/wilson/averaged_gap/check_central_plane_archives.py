"""Check the thermal moment tests against the two pinned gauge-field archives."""

import argparse
import hashlib
import lzma
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def full_squares(path, digest, period, origins, shifts):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Archive hash mismatch for {path.name}")
    records = lzma.decompress(data).decode("ascii").split("field ")[1:]
    assert len(records) == origins
    planes = defaultdict(list)
    for origin, record in enumerate(records):
        header, *lines = record.splitlines()
        assert int(header.split()[0]) == period
        if origins > 1:
            assert lines[0] == f"time_origin {origin}"
        entries = {}
        for line in lines:
            fields = line.split()
            if fields[0] != "cert_plane_gram":
                continue
            _, _, shift, spin, sink, source, *limits = fields
            key = int(shift), int(spin), sink, source
            lower, upper, imag_lower, imag_upper = (
                Fraction(float.fromhex(value)) for value in limits
            )
            assert key not in entries and lower <= upper and imag_lower <= 0 <= imag_upper
            entries[key] = lower, upper
        expected = {(s, sign, x, y) for s in shifts for sign in (-1, 1) for x in "EB" for y in "EB"}
        assert set(entries) == expected
        for key, bounds in entries.items():
            planes[key].append(bounds)
    full = {}
    for s in shifts:
        for sign in (-1, 1):
            entries = [box for x in "EB" for y in "EB" for box in planes[s, sign, x, y]]
            full[s, sign] = tuple(sum(box[side] for box in entries) / origins for side in (0, 1))
    return full


def main():
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive_directory", type=Path)
    root = parser.parse_args().archive_directory
    small = full_squares(root / "hot15_all_planes.xz",
                         "c8d71964884496054fcffb2303cbea9eefb36a70f1784e8eee8190719e59270a",
                         15, 1, range(-5, 10))
    for sign, bounds in [(1, (-349271, -348975)), (-1, (-1432336, -1432051))]:
        left, middle, right = (small[s, sign] for s in (-2, 0, 2))
        lower = left[0] - 2 * middle[1] + right[0]
        upper = left[1] - 2 * middle[0] + right[1]
        assert bounds[0] <= 10**9 * lower <= 10**9 * upper <= bounds[1]

    orbit = full_squares(root / "hot36_plane_orbit.xz",
                         "2d20d78e130280a0f566a0e0dac3f19381b7ab8e550917f13cf7d38560f0a9d9",
                         36, 36, range(-1, 2))
    left, middle, right = (orbit[s, 1] for s in (-1, 0, 1))
    assert min(left[0], middle[0], right[0]) > 0
    assert 10**15 * (middle[0]**2 - left[1] * right[1]) > 14526
    assert (61 * middle[0])**2 > 139**2 * left[1] * right[1]
    print("Verified two negative central moments and the 39/100 log-convexity obstruction.")


if __name__ == "__main__":
    main()
