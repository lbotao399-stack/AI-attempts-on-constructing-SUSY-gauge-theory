"""Replay the matched-step analysis of the 64 one-origin A8 chains."""
from collections import defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import zlib

import numpy as np

directory = Path(__file__).resolve().parent
probes = ("electric", "magnetic", "full")
masses = (-1/2592, -1/5184, 0.)


def read_chains():
    raw = gzip.decompress((directory / "ward-a8-first.rows.gz").read_bytes())
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == "2291c8b663eb2d171957ebadaa1867a51ca1c5b8758de1529df5fd541473ed00"
    chains = defaultdict(list)
    for line in raw.splitlines():
        data, crc = line.rsplit(b" ", 1)
        assert zlib.crc32(data) == int(crc)
        row = json.loads(data)
        seed = row["seed"]
        assert row["step"] == len(chains[seed])*32
        assert row["N"] == 6 and row["t"] == 2 and row["pure_sweeps"] == 256
        assert row["hot"] == bool(seed%2) and row["beta"] == (4,8)[(seed//2)%2]
        assert row["base"]["m"] == masses[1] and row["base"]["sign"] in (-1,1)
        if row["step"]:
            assert row["batch_size"] == 32 and row["kind"] == "batch"
            assert [e["m"] for e in row["endpoints"]] == [masses[0], masses[2]]
            assert row["endpoints"][1]["sign"] == 1
        chains[seed].append(row)
    assert set(chains) == set(range(700000,700064))
    return chains, digest


def one_chain(rows, start, end):
    # Rows summarize the inclusive steps k-31 through k at the base mass.
    weights = np.zeros(3)
    totals = np.zeros((3,3,3,2))
    prices = []
    accepted = 0
    negative = 0
    for r in rows:
        if not start < r["step"] <= end:
            continue
        accepted += r["accepted"]
        negative += r["negative_base_states"]
        weights[1] += r["batch_size"] - 2*r["negative_base_states"]
        totals[1] += r["sum_signed_base_channels"]
        prices.append(r["base"]["plaquette_price"])
        for i, e in zip((0,2),r["endpoints"]):
            weight = e["sign"] * np.exp(e["log_abs_pf"]-r["base"]["log_abs_pf"])
            weights[i] += weight
            totals[i] += weight*np.asarray(e["channels"])
    assert len(prices)*32 == end-start
    return weights, totals, np.mean(prices), accepted, negative


def ward(weights, totals):
    normalization = weights[:, None, None, None]
    mean = np.divide(totals, normalization, out=np.full_like(totals, np.nan), where=normalization != 0)
    c, tau, s = (mean[:,:,i] for i in range(3))
    delta = c[:,:,0]*tau[:,:,1] - c[:,:,1]*tau[:,:,0]
    numerator = s[:,:,1]*tau[:,:,0] - s[:,:,0]*tau[:,:,1]
    mass = np.divide(numerator, delta, out=np.full_like(delta, np.nan), where=delta != 0)
    return np.stack([delta,numerator,mass],axis=-1)


def finite_list(array):
    """JSON null marks an undefined signed normalization or fit."""
    return np.where(np.isfinite(array), array, None).tolist()


def group_summary(group, start, end):
    parts = [one_chain(rows,start,end) for rows in group]
    ws = np.array([p[0] for p in parts])
    sums = np.array([p[1] for p in parts])
    w = ws.sum(axis=0)
    total = sums.sum(axis=0)
    observed = ward(w,total)
    leave = np.array([ward(w-ws[i],total-sums[i]) for i in range(len(group))])
    scatter = np.where(np.isfinite(observed), np.sqrt(len(group)-1)*leave.std(axis=0), np.nan)
    split = observed[:,1,2]-observed[:,0,2]
    leave_split = leave[:,:,1,2]-leave[:,:,0,2]
    return dict(chains=len(group),base_states=len(group)*(end-start),
                accepted=sum(p[3] for p in parts),negative_base_states=sum(p[4] for p in parts),
                mean_batch_endpoint_price=np.mean([p[2] for p in parts]),
                ward=finite_list(observed),chain_jackknife=finite_list(scatter),
                leave_one_denominator_min=finite_list(leave[:,:,:,0].min(axis=0)),
                leave_one_denominator_max=finite_list(leave[:,:,:,0].max(axis=0)),
                magnetic_minus_electric_mass=finite_list(split),
                split_chain_jackknife=finite_list(np.where(np.isfinite(split), np.sqrt(len(group)-1)*leave_split.std(axis=0), np.nan)))


def analyze():
    chains, digest = read_chains()
    end = min(rows[-1]["step"] for rows in chains.values())
    assert end == 448
    groups = []
    for start,stop in ((0,224),(224,448)):
        for beta in (4,8):
            for label in ("cold","hot","pooled"):
                group = [rows for rows in chains.values() if rows[0]["beta"] == beta
                         and (label=="pooled" or rows[0]["hot"]==(label=="hot"))]
                groups.append(dict(window=[start,stop],beta=beta,initialization=label,
                                   **group_summary(group,start,stop)))
    batches = [r for rows in chains.values() for r in rows[1:]]
    return dict(raw_sha256=digest,raw_records=sum(map(len,chains.values())),
                complete_base_states=sum(r["batch_size"] for r in batches),
                all_negative_base_states=sum(r["negative_base_states"] for r in batches),
                all_maximum_residual=max(max(r["maximum_trial_residual"],r["base"]["source_residual"],
                    *(e["source_residual"] for e in r["endpoints"])) for r in batches),
                masses=["-1/2592","-1/5184","0"],probes=probes,
                ward_columns=["delta","numerator","ward_mass"],groups=groups)


if __name__=="__main__":
    print(json.dumps(analyze(),indent=2,allow_nan=False))
