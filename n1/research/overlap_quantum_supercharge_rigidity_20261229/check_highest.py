"""What the variations leave of the SU(2) tree cohomology, on colour singlets of highest weight for the dotted rotations.

    python3 -I -B -W error check_highest.py                         # w_1+w_2 <= 14, a few seconds
    python3 -I -B -W error check_highest.py --first 15 --last 16 --jobs 40 --threads 6    # about a minute

Needs a C++ compiler with OpenMP for highest.cpp, which computes the ranks modulo 2^31 - 19.  For w_1 >= w_2, r ghosts and h
letters b it gives the dimension of the space of highest weight vectors, and the rank of delta into it, alone, with the
variations E D F and with the products E F of physical.md.  A class of dotted spin s is counted once, at w_1 - w_2 = 2s.
"""
import argparse
import os
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
# (w_1, w_2): {(ghosts, letters b): multiplicity}
SURVIVE = {(1, 1): {(2, 0): 1}, (3, 3): {(2, 2): 1}, (5, 5): {(2, 4): 1, (5, 1): 1}, (6, 6): {(4, 2): 1},
           (7, 7): {(2, 6): 1, (5, 3): 1}, (8, 8): {(4, 4): 1, (7, 1): 1}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--first", type=int, default=2)
    ap.add_argument("--last", type=int, default=14)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--threads", type=int, default=4, help="OpenMP threads of each job")
    args = ap.parse_args()
    begin = time.time()
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        program = str(Path(tmp)/"highest")
        subprocess.run([shutil.which("c++") or "g++", "-O3", "-march=native", "-fopenmp", "-o", program,
                        str(HERE/"highest.cpp")], check=True)

        def run(task):
            done = subprocess.run([program, *map(str, task)], capture_output=True, text=True, check=True,
                                  env=dict(os.environ, OMP_NUM_THREADS=str(args.threads)))
            return [[int(x) for x in line.split("words")[0].replace(":", "").split()] for line in done.stdout.splitlines()]

        for total in range(args.first, args.last+1):
            degrees = [(total-b, b) for b in range(1, total//2+1)]
            tasks = sorted(((*w, h) for w in degrees for h in range(w[1]+1)), key=lambda t: (t[0]-t[1], abs(t[2]-2)))
            data = {tuple(row[:4]): row[4:] for rows in pool.map(run, tasks) for row in rows}
            zero = [0, 0, 0, 0]
            for w in degrees:
                left, tree, euler = {}, 0, 0
                for (*u, r, h), (dim, into, vary, made) in sorted(data.items()):
                    if tuple(u) != w:
                        continue
                    cohomology = dim - into - data.get((*w, r+1, h), zero)[1]
                    if made-into != cohomology:
                        raise SystemExit(f"FAIL products do not generate at {w}, r={r}, h={h}")
                    out = data.get((*w, r+1, h-1), zero)
                    rest = cohomology - (vary-into) - (out[2]-out[1])
                    tree, euler = tree+cohomology, euler+(-1)**r*dim
                    if rest:
                        left[r, h] = rest
                if left != SURVIVE.get(w, {}):
                    raise SystemExit(f"FAIL remaining classes at {w}: {left}")
                # the index is the sum of (pq)^(k(k+1)/2), so only scalars at triangular bidegrees contribute
                triangular = w[0] == w[1] and any(k*(k+1)//2 == w[0] for k in range(1, w[0]+1))
                if euler != int(triangular):
                    raise SystemExit(f"FAIL index at {w}: {euler}")
                if tree:
                    print(w, "tree cohomology", tree, "left (ghosts, b):", left or "none", flush=True)
    print(f"PASS {time.time()-begin:.0f}s")


if __name__ == "__main__":
    main()
