"""Rebuild the raw product detector from pinned rational inputs. Python 3.10+."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys
from zipfile import ZipFile

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

HASHES = {
    "C0C4_nonzero_exact": "ac40733daef4b3c21899d0a95375be1200723b6f95da64d90c6629a195780c8d",
    "full_hidden_product_exact": "2a4877c521f1bdba8288cd664af67afa0d82071e7b315a1c2453f21fd70c209a",
}


def dimensions():
    # Weight variables are the two holomorphic degrees, b count, c count,
    # and half the colour Cartan weight. The colour triplet has weights 1,0,-1.
    states = Counter({(0, 0, 0, 0, 0): 1})
    for b in (0, 1):
        for i in range(b, 8):
            for j in range(b, 7):
                if not i + j:
                    continue
                for color in (-1, 0, 1):
                    new = states.copy()
                    for (u, v, a, c, z), num in states.items():
                        for k in range(1, 7 if b else 2):
                            if u+i*k > 7 or v+j*k > 6 or a+b*k > 6 or c+(1-b)*k > 3:
                                break
                            new[u+i*k, v+j*k, a+b*k, c+(1-b)*k, z+color*k] += num
                    states = new
    return {a: sum(sign*states[u, v, a, 3, z]
                   for u, v, z, sign in [(6,6,0,1), (6,6,1,-1), (7,5,0,-1), (7,5,1,1)])
            for a in range(3, 7)}


def dot(form, poly):
    return sum((v * poly.get(w, 0) for w, v in form.items()), F(0))


def eliminate(poly, old, factor):
    for key, val in old.items():
        x = poly.get(key, 0) - factor * val
        if x:
            poly[key] = x
        else:
            poly.pop(key, None)


def solve(columns, values):
    """Solve f(column_i) = value_i exactly with one coordinate per pivot."""
    echelon = []
    for poly, value in zip(columns, values, strict=True):
        row = dict(poly)
        for key, old, val in echelon:
            if key in row:
                factor = row[key]
                eliminate(row, old, factor)
                value -= factor * val
        if not row:
            assert value == 0, value
            continue
        key = min(row)
        pivot = F(row[key])
        echelon.append((key, {w: c/pivot for w, c in row.items()}, value/pivot))
    form = {}
    for key, row, value in reversed(echelon):
        x = value - dot(form, row)
        if x:
            form[key] = x
    assert [dot(form, p) for p in columns] == values
    return form, len(echelon)


def verify_source(T, p, b):
    assert not T.rotation(p, 0) and not T.rotation(p, 1)
    for w in p:
        assert sum(u[0].startswith("b") for u in w) == b and len(w) == b+3
        assert all(b + sum(u[i] for u in w) == 6 for i in (1, 2))
        assert all(u[1] + u[2] or u[0].startswith("b") for u in w)
        assert T.canon(w) == (w, 1)
    # The coefficients of undifferentiated ghosts in Q0 are the colour action.
    image = T.qn(0, p)
    assert all(i+j or label.startswith("b") for w in image for label,i,j in w)
    return image


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("root", type=Path, help="Quantum-BPS-Ring/nonperturbative-lift")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    sys.path.insert(0, str(args.root.resolve() / "checks"))
    from su2_boundary import RationalWitness, PureSU2, star
    T = PureSU2()
    with ZipFile(args.root / "artifacts/nonperturbative-certificates.zip") as z:
        def load(name):
            data = z.read("rational_c4/"+name+".pkl")
            assert sha256(data).hexdigest() == HASHES[name]
            return RationalWitness(BytesIO(data)).load()
        det = load("C0C4_nonzero_exact")
        full = load("full_hidden_product_exact")

    dims = dimensions()
    assert dims == {3:47, 4:5, 5:0, 6:0}
    print("source dimensions", dims, flush=True)
    # F_2 is supported on Cartan words, so it annihilates Q0 without a rank test.
    forms = {2: det["functional"]}
    assert all(label.endswith("h1") for w in forms[2] for label, _, _ in w)
    for b, rank in [(3, 19), (4, 2)]:
        basis = det["spaces"][b, 3, 6]["basis"]
        assert len(basis) == solve(basis, [F(0)]*len(basis))[1] == dims[b]
        columns = [verify_source(T, p, b) for p in basis]
        rhs = [-sum(dot(forms[b-j], T.qn(j, p)) for j in range(1, b-1))
               for p in basis]
        forms[b], actual = solve(columns, rhs)
        assert actual == rank
        print("b", b, "Q0 rank", actual, "dual terms", len(forms[b]), flush=True)
    # Recompute every coefficient used below, including the forest terms.
    examples = {}
    for name, left, right, expected in [
            ("P", full["C2"], full["C2"], 3),
            ("L", [full["C0"]], full["C4_source"], 1)]:
        pieces = []
        for order in range(3):
            product = T.add(*(star(T, order-i-j, a, b)
                              for i, a in enumerate(left) for j, b in enumerate(right)
                              if i+j <= order))
            assert product == full[name][order], (name, order, len(product))
            pieces.append(dot(forms[4-order], product))
            print(name, order, len(product), pieces[-1], flush=True)
        assert sum(pieces) == expected, pieces
        examples[name] = list(map(str, pieces))
    result = {"weights": [6,6], "ghost_number": 4, "pieces": examples,
              "functional": {str(b): [[str(v), w] for w,v in sorted(f.items())]
                             for b,f in sorted(forms.items())}}
    if args.output:
        args.output.write_text(json.dumps(result, indent=1)+"\n")
    print("PASS: raw detector on scalar boundaries, C2 squared, C0 times stored C4")


if __name__ == "__main__":
    main()
