"""Print the quantum supercharge on a product of traces of physical letters, for SU(N) with N as a symbol.

    python3 -I -B act_physical.py "tr(f f)"
    python3 -I -B act_physical.py "tr(f f) tr(f f)" --loops 3
    python3 -I -B act_physical.py "tr(f10 l01 f)"        f10 is D_1 f, l01 is the gaugino with dotted index 2, l11 is D_(1 l_2)

The digits count the symmetrized covariant derivatives D_{+1}, D_{+2}. For the gaugino l its own dotted index is counted as well.
The unit of the n-loop line is (g^2/16 pi^2)^n. See operators.md for the conventions.
"""
import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from traces import B, C, apply, poly  # noqa: E402


def parse(text):
    traces = []
    for body in re.findall(r"tr\(([^()]*)\)", text):
        t = []
        for item in body.split():
            m = re.fullmatch(r"([fl])(?:(\d)(\d))?", item)
            if not m or m[1] == "l" and m[2] is None or m[1] == "l" and m[2]+m[3] == "00":
                raise SystemExit(f"cannot read {item!r}")
            t.append((C if m[1] == "l" else B, (int(m[2] or 0), int(m[3] or 0))))
        traces.append(tuple(t))
    return poly(*traces)


def show(word):
    return " ".join("tr(" + " ".join("fl"[p]+(f"{i}{j}" if p or i or j else "") for p, (i, j) in t) + ")" for t in word) or "1"


def number(c):
    return " + ".join(f"{v}" + ("" if not p else " N" if p == 1 else f" N^{p}") for p, v in sorted(c.items(), reverse=True))


def physical(n, p):
    """In these letters the n-loop charge is -2 (g^2/16 pi^2)^n d_n, with d_n in units k = 1."""
    return {w: {q: -2*v for q, v in c.items()} for w, c in apply(n, p, relative=True).items()}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("operator")
    ap.add_argument("--loops", type=int, default=2)
    a = ap.parse_args()
    p = parse(a.operator)
    if not p:
        raise SystemExit("the operator is zero")
    for n in range(a.loops+1):
        q = physical(n, p)
        print(f"Q_{n}: {len(q)} terms")
        for w, c in sorted(q.items()):
            print(f"  ({number(c)})  {show(w)}")


if __name__ == "__main__":
    main()
