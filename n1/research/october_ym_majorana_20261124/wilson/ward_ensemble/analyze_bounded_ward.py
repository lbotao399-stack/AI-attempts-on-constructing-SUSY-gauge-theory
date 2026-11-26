"""Replay the first four-chain pilot using bounded elementary marks on independent fields."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import zlib
import numpy as np


def read_chains(path, *, all_origins=False):
    raw = (
        gzip.decompress(path.read_bytes())
        if path.suffix == ".gz"
        else path.read_bytes()
    )
    chains = {seed: [] for seed in range(819000, 819004)}
    expected_sites = list(range(6**3)) if all_origins else [0, 21, 111, 126]
    jobs = set()
    for line in raw.splitlines():
        payload, crc = line.rsplit(b" ", 1)
        if zlib.crc32(payload) != int(crc):
            raise ValueError("Corrupt pilot record")
        row = json.loads(payload)
        seed = row["seed"]
        jobs.add(row["job"])
        chain = chains[seed]
        center = Fraction(-3, 4) if seed < 819002 else Fraction(-7, 8)
        assert row["masses"] == [str(center + Fraction(i, 5184)) for i in (-1, 0, 1)]
        assert row["step"] == len(chain) and row["kind"] == "bounded_ward"
        assert (
            row["source_sites"] == expected_sites
            and row["beta"] == 8
            and row["side"] == 6
        )
        assert (
            row["pure_sweeps"] == 256
            and row["fraction"] == row["haar_probability"] == 1 / 64
        )
        assert row["proposal"] in (("initial",) if not chain else ("haar", "wilson"))
        assert np.isfinite(row["trial_residual"]) and 0 <= row["trial_residual"] <= 1e-8
        weight = np.asarray(row["signed_weight"])
        channels = np.asarray(row["signed_channels"])
        assert weight.shape == (3,) and channels.shape == (3, 3, 3, 2)
        peaks = np.maximum(np.abs(weight), np.abs(channels).reshape(3, 18).max(axis=1))
        assert (
            np.isfinite(peaks).all() and max(peaks) <= 1 and abs(sum(peaks) - 1) < 1e-12
        )
        if chain and not row["accepted"]:
            for key in (
                "signed_weight",
                "signed_channels",
                "wilson_price",
                "log_envelope",
            ):
                assert row[key] == chain[-1][key]
        chain.append(row)
    assert all(chains.values()) and len(jobs) == 1
    return chains, hashlib.sha256(raw).hexdigest()


def products(left, right):
    chi = left[:, :, 0, :]
    mix = right[:, :, 1, :]
    current = left[:, :, 2, :]
    denominator = chi[:, :, 0] * mix[:, :, 1] - chi[:, :, 1] * mix[:, :, 0]
    numerator = current[:, :, 1] * mix[:, :, 0] - current[:, :, 0] * mix[:, :, 1]
    return np.stack([denominator, numerator], axis=-1)


def replay(path, end, *, all_origins=False):
    chains, digest = read_chains(path, all_origins=all_origins)
    common = min(len(rows) - 1 for rows in chains.values())
    end = common - common % 2 if end is None else end
    if end <= 0 or end % 2 or end > common:
        raise ValueError("Choose an even common step present in all four chains")
    report = dict(
        raw_sha256=digest,
        job=chains[819000][0]["job"],
        common_step=end,
        probe_order=["electric", "magnetic", "full"],
        determinant_order=["denominator", "numerator"],
        groups=[],
    )
    if all_origins:
        report["source_sites"] = chains[819000][0]["source_sites"]
    for first in (819000, 819002):
        pair = [chains[first], chains[first + 1]]
        for start, stop in ((0, end // 2), (end // 2, end)):
            windows = [chain[start + 1 : stop + 1] for chain in pair]
            marks = [
                np.mean([r["signed_channels"] for r in rows], axis=0)
                for rows in windows
            ]
            cross = (products(*marks) + products(*reversed(marks))) / 2
            weights = [
                np.mean([r["signed_weight"] for r in rows], axis=0).tolist()
                for rows in windows
            ]
            for i, mass in enumerate(pair[0][0]["masses"]):
                ratios = [float(n / d) if d != 0 else None for d, n in cross[i]]
                report["groups"].append(
                    dict(
                        window=[start, stop],
                        center=pair[0][0]["masses"][1],
                        mass=mass,
                        seeds=[first, first + 1],
                        mean_signed_weight=[w[i] for w in weights],
                        accepted=[sum(r["accepted"] for r in rows) for rows in windows],
                        negative_retained=[
                            sum(r["signed_weight"][i] < 0 for r in rows)
                            for rows in windows
                        ],
                        cross_chain_determinants=cross[i].tolist(),
                        cross_chain_ratio=ratios,
                    )
                )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--end", type=int)
    parser.add_argument("--all-origins", action="store_true")
    args = parser.parse_args()
    print(json.dumps(replay(args.checkpoint, args.end, all_origins=args.all_origins), indent=2, allow_nan=False))
