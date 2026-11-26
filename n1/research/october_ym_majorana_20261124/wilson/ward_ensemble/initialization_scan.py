"""Replay the dependence of the finite Ward fits on the hot-start weight."""
import argparse
import gzip
import json
import zlib
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import sympy as sp

from analyze_extended_ward import analyze

hot_weight = sp.Symbol("hot_weight")


def chain_means(path, start, end):
    """Keep each recorded decimal exact when summing the retained base channels."""
    sums = {}
    steps = defaultdict(int)
    negative = defaultdict(int)
    with gzip.open(path, "rb") as stream:
        for line in stream:
            data, crc = line.rsplit(b" ", 1)
            if zlib.crc32(data) != int(crc):
                raise ValueError("Worker record checksum mismatch")
            row = json.loads(data, parse_float=Decimal)
            if not start < row["step"] <= end:
                continue
            key = Fraction(row["base"]["m"]), row["hot"], row["seed"]
            totals = sums.setdefault(key, [Fraction(0)] * 18)
            entries = [entry for probe in row["sum_signed_base_channels"]
                       for channel in probe for entry in channel]
            if len(entries) != len(totals):
                raise ValueError("Incomplete source channels")
            for i, entry in enumerate(entries):
                totals[i] += Fraction(entry)
            steps[key] += row["batch_size"]
            negative[key] += row["negative_base_states"]
    if set(steps.values()) != {end-start} or len(sums) != 12:
        raise ValueError("Unequal chain lengths or incomplete seed coverage")
    strata = defaultdict(lambda: defaultdict(list))
    for (mass, hot, seed), totals in sorted(sums.items()):
        strata[mass][hot].append([entry / (end-start) for entry in totals])
    return strata, negative


def distinct_pairs(first, second, first_channel, numerator):
    """Ordered distinct-chain U-statistic, following cross_chain_ward.py."""
    values = []
    for i, left in enumerate(first):
        for j, right in enumerate(second):
            if first is second and i == j:
                continue
            chi0, chi1, _, _, s0, s1 = left[first_channel:first_channel+6]
            t0, t1 = right[first_channel+2:first_channel+4]
            values.append(s1*t0 - s0*t1 if numerator else chi0*t1 - chi1*t0)
    return sum(values) / len(values)


def determinant(cold, hot, probe, numerator):
    def product(left, right):
        return distinct_pairs(left, right, 6*probe, numerator)
    w = hot_weight
    return sp.Poly((1-w)**2*product(cold, cold)
                   + w*(1-w)*(product(cold, hot) + product(hot, cold))
                   + w**2*product(hot, hot), w, domain=sp.QQ)


def profile(poly):
    """Isolate all roots on [0,1] over the rationals, including multiplicities."""
    if poly.is_zero:
        return {"identically_zero": True}
    roots = poly.intervals(inf=0, sup=1, eps=sp.Rational(1, 65536))
    return {"sign_cold": int(sp.sign(poly.eval(0))),
            "sign_equal": int(sp.sign(poly.eval(sp.Rational(1, 2)))),
            "sign_hot": int(sp.sign(poly.eval(1))),
            "roots": [[str(lo), str(hi), multiplicity] for (lo, hi), multiplicity in roots]}


def replay(path):
    validated = analyze(path)  # validates masses, seeds, temporal sources and every batch
    end = validated["common_last_step"]
    windows = []
    for start, stop in ((0, end//2), (end//2, end)):
        groups, negative = chain_means(path, start, stop)
        for mass, strata in sorted(groups.items(), reverse=True):
            cold, hot = strata[False], strata[True]
            if len(cold) != 2 or len(hot) != 2:
                raise ValueError("Expected two independent seeds per initialization")
            pairs = [[determinant(cold, hot, probe, numerator) for numerator in (False, True)]
                     for probe in range(3)]
            rows = {name: {"denominator": profile(den), "numerator": profile(num)}
                    for name, (den, num) in zip(validated["probes"], pairs)}
            (de, ne), (dm, nm), _ = pairs
            # Multiply the magnetic-minus-electric ratio by its squared denominators.
            difference = (nm*de - ne*dm) * de * dm
            windows.append({"window": [start+1, stop], "mass": str(mass),
                            "negative_by_seed": {str(k[2]): v for k, v in negative.items() if k[0] == mass},
                            "probes": rows, "magnetic_minus_electric_sign": profile(difference)})
    return {"raw_sha256": validated["raw_sha256"], "base_states": validated["base_states"],
            "negative_base_states": validated["negative_base_states"], "windows": windows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    print(json.dumps(replay(parser.parse_args().checkpoint), indent=2))
