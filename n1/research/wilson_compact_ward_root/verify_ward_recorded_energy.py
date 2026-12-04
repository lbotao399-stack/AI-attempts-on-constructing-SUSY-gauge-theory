"""Compare the recorded thermal starts with the unrestricted energy-moment sign test."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, floor
from pathlib import Path
import json
import runpy
import subprocess
import tempfile


PIN = "7edf83203d21f2ba98f3566d86c5d56dca80c5e4"
BASE = "n1/research/openai_november_reproduction_20261201/majorana_elimination/"
INPUTS = ("check_rhmc_ward_start_mixtures.py", "check_rhmc_ward_multiperiod.py",
          "check_rhmc_ward_first_batches.py", "check_winding_origins.py",
          "check_winding.py", "check_matched_seams.py",
          "rhmc_ward_multiperiod.json.xz", "rhmc_ward_start_mixtures.json.xz")


def read_checkpoints(supplier, period, count):
    records = []
    for run in supplier["expand_runs"]():
        if run["period"] != period:
            continue
        rows, digests, _ = supplier["measurements"](run, period, count)
        raw = [json.loads(line) for line in run["raw"].splitlines()]
        for batch, (field, digest) in enumerate(zip(rows, digests, strict=True)):
            origin = raw[5*batch + 2]
            assert origin["origin"] == 0 and origin["sha256"] == digest
            header = origin["ward"].splitlines()[0].split()
            assert header[:3] == ["converted", str(period), "0"]
            energy = Fraction(header[6])
            assert abs(energy - 6*period**4*(1-Fraction(header[3]))) < Fraction(1, 10**6)
            records.append((energy, field, run["chain"], digest))
    return records


def bounds(intervals):
    return (floor(min(x[0] for x in intervals) * 10**18),
            ceil(max(x[1] for x in intervals) * 10**18))


def independent_tails(supplier, records):
    descending = sorted(records, key=lambda record: -record[0])
    assert len({record[0] for record in records}) == len(records)
    ordered_fields = [record[1] for record in descending]
    tails = [supplier["mean_rows"](ordered_fields[:length])
             for length in range(1, len(records) + 1)]
    return [supplier["paired"](left, right)[0]
            for left, right in combinations_with_replacement(tails, 2)]


def total_energy_tails(supplier, records, count, distinct):
    pairs = []
    total = len(records)*(len(records)-count) if distinct else len(records)**2
    for i, j in combinations_with_replacement(range(len(records)), 2):
        if distinct and records[i][2] == records[j][2]:
            continue
        energy, left, _, _ = records[i]
        other_energy, right, _, _ = records[j]
        numerator, _ = supplier["paired"](left, right)
        weight = Fraction(1 if i == j else 2, total)
        pairs.append((energy+other_energy, weight*numerator[0], weight*numerator[1], weight))
    pairs.sort(reverse=True)
    assert len({p[0] for p in pairs}) == len(pairs)
    lo = hi = mass = 0
    means = []
    for _, lower, upper, weight in pairs:
        lo += lower
        hi += upper
        mass += weight
        means.append((lo/mass, hi/mass))
    assert mass == 1
    assert min(a[0]-b[0] for a, b in zip(pairs, pairs[1:])) > Fraction(1, 10**5)
    return means


def main():
    root = Path(__file__).resolve().parents[3]
    with tempfile.TemporaryDirectory() as folder:
        directory = Path(folder)
        for filename in INPUTS:
            contents = subprocess.check_output(["git","show",PIN+":"+BASE+filename],cwd=root)
            (directory/filename).write_bytes(contents)
        supplier = runpy.run_path(str(directory/INPUTS[0]))
        expected = {36: ((-56246422, -11660942), (-47954615, -11660921),
                         (-47261375, -10055901)),
                    42: ((277054, 2389400), (277054, 1735925), (42043, 2052244))}
        for period, count in ((36, 8), (42, 1)):
            records = read_checkpoints(supplier, period, count)
            assert len({r[3] for r in records}) == len(records) == {36: 64, 42: 6}[period]
            smallest = min(records, key=lambda r: r[0])
            assert all(0 < r[0] < 6*period**4 for r in records)
            mirror_limit = bounds([supplier["paired"](smallest[1], smallest[1])[0]])
            assert mirror_limit == {36: (-29394, -29360), 42: (39752, 39836)}[period]
            print(period, "center-reflected high-order limit x 10^18", mirror_limit)
            results = [independent_tails(supplier, records)]
            for distinct in (False, True):
                results.append(total_energy_tails(supplier, records, count, distinct))
            for label, intervals, target in zip(
                    ("independent filters", "total energy", "distinct seeds"),
                    results, expected[period], strict=True):
                result = bounds(intervals)
                assert result == target
                print(period, label, len(intervals), "tail intervals; x 10^18", result)


if __name__ == "__main__":
    main()
