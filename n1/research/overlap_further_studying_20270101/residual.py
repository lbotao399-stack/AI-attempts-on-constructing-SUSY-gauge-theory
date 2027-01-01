"""Build the two physical trial primitives, independently of a charge conjugation."""
from pathlib import Path
from zipfile import ZipFile
from io import BytesIO
from hashlib import sha256
from fractions import Fraction as F
import sys
import json
from detector import HASHES, eliminate, dot, verify_source


def preimage(T, basis, target, b):
    columns = []
    for i, p in enumerate(basis):
        col = verify_source(T, p, b)
        w = {i: F(1)}
        for key, row, v in columns:
            if key in col:
                scale = col[key]
                eliminate(col, row, scale)
                eliminate(w, v, scale)
        if col:
            key = min(col)
            div = F(col[key])
            columns.append((key, {x:y/div for x,y in col.items()}, {x:y/div for x,y in w.items()}))
    rest = dict(target)
    solution = {}
    for key, row, w in columns:
        if key in rest:
            scale = rest[key]
            eliminate(rest, row, scale)
            eliminate(solution, w, -scale)
    assert not rest, (b, len(rest))
    ans = T.add(*(T.scale(basis[i], c) for i,c in solution.items()))
    assert T.qn(0, ans) == target
    return ans, solution


def main():
    root = Path(sys.argv[1])
    sys.path.insert(0, str(root.resolve() / "checks"))
    from su2_boundary import RationalWitness, PureSU2
    T = PureSU2()
    with ZipFile(root/"artifacts/nonperturbative-certificates.zip") as z:
        def load(name):
            raw = z.read("rational_c4/"+name+".pkl")
            assert sha256(raw).hexdigest() == HASHES[name]
            return RationalWitness(BytesIO(raw)).load()
        det = load("C0C4_nonzero_exact")
        products = load("full_hidden_product_exact")
    result = {}
    for tag, value in [("P",3), ("L",1)]:
        p4, p3, p2 = products[tag][:3]
        a, u = preimage(T, det["spaces"][4,3,6]["basis"], p4, 4)
        b, v = preimage(T, det["spaces"][3,3,6]["basis"],
                        T.add(p3, T.scale(T.qn(1,a),-1)), 3)
        first, second = T.qn(1,b), T.qn(2,a)
        rem = T.add(p2, T.scale(first,-1), T.scale(second,-1))
        assert not T.qn(0, rem)
        f = det["functional"]
        terms = [dot(f, t) for t in (p2, first, second)]
        assert terms[0]-terms[1]-terms[2] == dot(f, rem) == value
        assert len(f) == 2
        def compact(w):
            return {str(k):str(c) for k,c in sorted(w.items())}
        result[tag] = dict(primitive4=compact(u), primitive3=compact(v),
                           terms=list(map(str,terms)), value=value,
                           counts=list(map(len,[a,b,rem])))
        print(tag, result[tag], flush=True)
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    main()
