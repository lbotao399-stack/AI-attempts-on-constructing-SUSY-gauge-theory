"""Replay the four-origin Ward mass scan at equal chain lengths."""
import argparse
from collections import defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import zlib

from analyze_first_chains import group_summary, probes


def read_recorded_chains(path):
    raw = gzip.decompress(path.read_bytes())
    chains = defaultdict(list)
    for line in raw.splitlines():
        data, crc = line.rsplit(b" ", 1)
        assert zlib.crc32(data) == int(crc)
        row = json.loads(data)
        seed = row["seed"]
        beta = (4, 8)[(seed // 2) % 2]
        scaled = (None, -2, -3, -4)[(seed // 4) % 4]
        mass = -1 / 5184 if scaled is None else scaled / beta
        assert row["step"] == len(chains[seed]) * 32
        assert row["hot"] == bool(seed % 2) and row["beta"] == beta
        assert row["N"] == 6 and row["t"] == 2 and row["pure_sweeps"] == 256
        assert row["source_sites"] == [0, 21, 111, 126]
        assert row["base"]["m"] == mass and row["base"]["sign"] in (-1, 1)
        if row["step"]:
            assert row["kind"] == "batch" and row["batch_size"] == 32
            assert row["fraction"] == 0.5
            assert 0 <= row["negative_base_states"] <= 32 and 0 <= row["accepted"] <= 32
            assert [e["m"] for e in row["endpoints"]] == [mass - 1 / 5184, mass + 1 / 5184]
            assert all(e["sign"] in (-1, 1) for e in row["endpoints"])
        else:
            assert row["kind"] == "start"
        chains[seed].append(row)
    assert set(chains) == set(range(720000, 720064))
    lengths = {rows[-1]["step"] for rows in chains.values()}
    assert len(lengths) == 1
    return chains, lengths.pop(), hashlib.sha256(raw).hexdigest()


def analyze(path):
    chains, end, digest = read_recorded_chains(path)
    assert end >= 64 and end % 64 == 0
    groups = []
    for beta in (4, 8):
        for mass in (-1 / 5184, -2 / beta, -3 / beta, -4 / beta):
            for label in ("cold", "hot", "pooled"):
                sample = [r for r in chains.values()
                          if r[0]["beta"] == beta and r[0]["base"]["m"] == mass
                          and (label == "pooled" or r[0]["hot"] == (label == "hot"))]
                assert len(sample) == (8 if label == "pooled" else 4)
                for start, stop in ((0, end // 2), (end // 2, end)):
                    groups.append(dict(beta=beta, base_mass=mass, initialization=label,
                                       window=[start, stop], **group_summary(sample, start, stop)))
    batches = [r for rows in chains.values() for r in rows[1:]]
    return dict(raw_sha256=digest, chains=len(chains), common_last_step=end,
                base_states=end * len(chains),
                negative_base_states=sum(r["negative_base_states"] for r in batches),
                max_trial_source_residual=max(r["maximum_trial_residual"] for r in batches),
                max_retained_source_residual=max(o["source_residual"] for rows in chains.values()
                     for r in rows for o in (r["base"], *r.get("endpoints", []))),
                probes=probes, mass_axis=["lower endpoint", "base", "upper endpoint"],
                ward_columns=["delta", "numerator", "ward_mass"], groups=groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    args = parser.parse_args()
    print(json.dumps(analyze(args.checkpoint), indent=2, allow_nan=False))
