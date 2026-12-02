"""Enclose the thermal Wilson scalar tangent by positive Jensen and chord rules."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import subprocess

REVISION = "375d6163f41b28920b69e719b300b5aaa38eb3a5"
NODES = "n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/check_one_loop_mass.py"
NODE_HASH = "d3c59e66068d16b4556aa4d2163386f7b4520210414012955635239112f27b66"
SCALE = 2**52


def load_nodes(path):
    if path:
        source = path.read_bytes()
    else:
        source = subprocess.check_output(["git", "show", f"{REVISION}:{NODES}"],
                                         cwd=Path(__file__).resolve().parent)
    if sha256(source).hexdigest() != NODE_HASH:
        raise ValueError("Unexpected quadrature node source")
    namespace = {"__name__": "wilson_nodes"}
    exec(compile(source, NODES, "exec"), namespace)
    assert namespace["SCALE"] == SCALE
    return namespace["quadrature_nodes"]


def value(x, y, z, upper):
    total = x+y+z
    if not total:
        return 3*SCALE
    pairs = x*y+y*z+z*x
    linear = SCALE+total
    rad = total*SCALE+pairs
    square = rad*(rad+2*SCALE*linear)
    root = isqrt(square)
    if not upper and root*root != square:
        root += 1
    numerator = 3*SCALE**2*(root+total**2-pairs)
    denominator = linear*root
    return -(-numerator//denominator) if upper else numerator//denominator


def shard(nodes, weights, upper, offset, workers):
    result = 0
    for k in range(offset, len(nodes), workers):
        for j in range(k+1):
            for i in range(j+1):
                multiplicity = 1 if i == k else 3 if i == j or j == k else 6
                result += (multiplicity * weights[i]*weights[j]*weights[k] *
                           value(nodes[i], nodes[j], nodes[k], upper))
    return result


def enclose(n, workers, node_file):
    means, knots, weights = load_nodes(node_file)(n)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        results = []
        for nodes, w, upper in ((means, [1]*n, False), (knots, weights, True)):
            parts = [pool.submit(shard, nodes, w, upper, i, workers) for i in range(workers)]
            denom = n**3 * (SCALE**4 if upper else SCALE)
            results.append(Fraction(sum(p.result() for p in parts), denom))
    low, high = results
    assert Fraction(3, 4) < low <= high < 3
    return low, high


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=64)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--node-file", type=Path)
    args = parser.parse_args()
    if args.n < 2 or args.n & (args.n-1) or args.workers < 1:
        parser.error("Use a power-of-two grid and a positive worker count")
    low, high = enclose(args.n, args.workers, args.node_file)
    scale = 10**9
    print(args.n, low, high, flush=True)
    print(f"{int(scale*low)} <= 10^9 A <= {-((-scale*high)//1)}")
