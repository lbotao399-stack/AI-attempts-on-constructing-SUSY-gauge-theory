"""Replay the first complete seed quartets of the two 216-side October production jobs."""

from collections import defaultdict
from fractions import Fraction
import json
from math import isfinite
from pathlib import Path
import zlib


def summarize(path):
    data = defaultdict(list)
    expected = {
        **dict.fromkeys(range(840000, 840004), "5797444"),
        **dict.fromkeys(range(842000, 842012), "5805059"),
    }
    seen = set()
    for line in path.read_bytes().splitlines():
        payload, crc = line.rsplit(b" ", 1)
        assert zlib.crc32(payload) == int(crc)
        job, rank, side, z, seed, steps, value, residual, trial, seconds = json.loads(
            payload
        )
        assert job == expected[seed] and seed not in seen and side == 216
        assert 0 <= rank < (6 if job == "5797444" else 3) and 0 < steps <= 512
        assert (
            all(map(isfinite, (value, residual, trial, seconds)))
            and 0 <= residual <= 1e-8
            and seconds > 0
        )
        assert -3 / 2591 - 1e-8 <= value <= trial + 1e-8
        assert Fraction(str(z)) == Fraction(364 + 2 * (seed % 4), 100)
        data[z].append((value, residual))
        seen.add(seed)
    assert seen == set(expected)
    return [
        dict(
            z=z,
            seeds=len(rows),
            subthreshold=sum(Fraction(value) < Fraction(1, 72) for value, _ in rows),
            minimum_ritz=min(v for v, _ in rows),
            maximum_ritz=max(v for v, _ in rows),
            maximum_residual=max(r for _, r in rows),
        )
        for z, rows in sorted(data.items())
    ]


if __name__ == "__main__":
    print(
        json.dumps(
            summarize(Path(__file__).with_name("b08-sampled216-first16.rows")), indent=2
        )
    )
