"""Check complete, equal-stiffness seed cycles of the two flat-input October ensembles."""
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import zlib


def replay(path):
    expected = {(144, 300000 + 1024*j + k): 360+2*(k%8)
                for j in range(16) for k in range(128)}
    for base, count in ((840000, 12), (842000, 24), (844000, 4)):
        expected.update({(216, base+k): 364+2*(k%4) for k in range(count)})
    seen = set()
    groups = defaultdict(list)
    raw = gzip.decompress(path.read_bytes())
    for line in raw.splitlines():
        payload, crc = line.rsplit(b" ", 1)
        assert zlib.crc32(payload) == int(crc)
        job, rank, side, z, seed, steps, value, residual, trial, seconds = json.loads(payload, parse_float=Decimal)
        key = side, seed
        assert key in expected and key not in seen and expected[key] == 100*z
        assert job.isdigit() and 0 <= rank < 24 and steps > 0 and seconds > 0
        assert value.is_finite() and residual.is_finite() and trial.is_finite()
        assert 0 <= residual <= Decimal("1e-8")
        assert Fraction(-3,2591)-Fraction(1,10**8) <= Fraction(value) <= Fraction(trial)+Fraction(1,10**8)
        seen.add(key)
        groups[side, str(z)].append((value, residual))
    assert seen == set(expected)
    rows = []
    target = Fraction(1, 72)
    for (side, z), values in sorted(groups.items()):
        rows.append(dict(side=side, z=z, draws=len(values),
                         below=sum(Fraction(v)<target for v, _ in values),
                         within_residual=sum(abs(Fraction(v)-target)<=Fraction(r) for v,r in values),
                         least_recorded=str(min(v for v, _ in values)),
                         greatest_recorded=str(max(v for v, _ in values))))
    return dict(raw_sha256=hashlib.sha256(raw).hexdigest(), rows=rows)


if __name__ == "__main__":
    print(json.dumps(replay(Path(__file__).with_name("b08-gap-144-216-matched.rows.gz")), indent=2))
