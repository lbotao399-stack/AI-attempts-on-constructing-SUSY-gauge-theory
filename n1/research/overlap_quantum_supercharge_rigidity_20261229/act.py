"""Print the quantum supercharge on an SU(2) word, one line per loop order and term.

    python3 -I -B act.py "b1 b1 b2 b2"        letters b or c, colour 1..3, optional derivatives as in b2_10
    python3 -I -B act.py "b1 b2_10 b3_01" --tree    also print the tree part (with undifferentiated ghosts)
"""
import argparse
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import fan  # noqa: E402
from pure_bf import B, C, Jet, accumulate  # noqa: E402


def parse(text):
    word = []
    for item in text.split():
        m = re.fullmatch(r"([bc])([123])(?:_(\d)(\d))?", item)
        if not m:
            raise SystemExit(f"cannot read {item!r}")
        word.append(Jet(C if m[1] == "c" else B, int(m[2])-1, (int(m[3] or 0), int(m[4] or 0))))
    out = {}
    accumulate(out, tuple(word))
    return out


def show(word):
    return " ".join(f"{'bc'[x.parity]}{x.color+1}" + (f"_{x.index[0]}{x.index[1]}" if any(x.index) else "") for x in word)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("word")
    ap.add_argument("--tree", action="store_true")
    a = ap.parse_args()
    p = parse(a.word)
    if not p:
        raise SystemExit("the word is zero")
    top = max(len(w) for w in p)
    for n in range(0 if a.tree else 1, top):
        q = fan(n, p, relative=False)
        print(f"Q_{n}: {len(q)} terms")
        for w, c in sorted(q.items()):
            print(f"  {c!s:>10}  {show(w)}")


if __name__ == "__main__":
    main()
