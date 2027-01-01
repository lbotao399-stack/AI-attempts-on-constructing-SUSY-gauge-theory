"""Exact one-b representative of the (5,5) SU(2) partner."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
from zipfile import ZipFile

from detector import solve
from normal import BRACKET, COLORS, DIGEST, gauge, read, signed, vary
from upper import dimension, odd

LABELS = {"E": "e12", "F": "e21", "H": "h1"}
REVERSE = {v: k for k, v in LABELS.items()}


def convert(T, p):
    out = defaultdict(F)
    for w, c in p.items():
        key, sign = T.canon(tuple((k+LABELS[l], i, j) for k, l, i, j in w))
        if sign:
            out[key] += sign*c
    return T.fin(out)


def unpack(p):
    out = {}
    for w, c in p.items():
        key, sign = signed(tuple((l[0], REVERSE[l[1:]], i, j) for l, i, j in w))
        assert sign and key not in out
        out[key] = c*sign
    return out


def colors():
    for x, y, z, w in product(COLORS, repeat=4):
        trace = 2 if z == w == "H" else int({z,w} == {"E","F"})
        for u in COLORS:
            c = BRACKET.get((x, y, u), 0)*trace
            if c:
                yield ("b"+LABELS[u],)+tuple("c"+LABELS[t] for t in (x,y,z,w)), c


def paired_colors():
    def trace(x,y):
        return 2 if x == y == "H" else int({x,y} == {"E","F"})
    for x,y,z,w,v in product(COLORS,repeat=5):
        c = trace(y,z)*trace(w,v)
        if c:
            yield ("b"+LABELS[x],)+tuple("c"+LABELS[t] for t in (x,y,z,w,v)), c


def minimal(T):
    def sing(w):
        return sum(odd(8,5,w,-z)-odd(8,5,w,1-z) for z in (-1,0,1))

    codes = ("12121345", "12122345", "12123445", "12132345",
             "12132445", "12142435", "12232345", "12232445",
             "12233445", "12242435", "12243435", "12243445")
    cols = []
    for code in codes:
        p = graph(T,code,slots=6)
        scalar(T,p)
        assert all(len(w)==6 and w[0][1:]==(0,0) for w in p)
        cols.append(T.add(T.q0(p),T.qn(1,p)))
    rank = solve(cols,[F(0)]*len(cols))[1]
    assert rank == sing(4)-sing(3) == 12
    print("undifferentiated b dimension and joint rank",rank)


def graph(T, code, slots=5):
    assert len(code) == 8
    edges = list(zip(map(int,code[::2]),map(int,code[1::2])))
    assert all(0 <= i < j < slots for i,j in edges) and code.count("0") <= 6-slots
    assert all(str(i) in code for i in range(1,slots))
    acc = defaultdict(F)
    for mask in product((0,1),repeat=4):
        indices = [[0,0] for _ in range(slots)]
        for bit, (i,j) in zip(mask,edges):
            indices[i][bit] += 1
            indices[j][1-bit] += 1
        for labels, a in (colors() if slots == 5 else paired_colors()):
            key, sign = T.canon(tuple((l,i,j) for l,(i,j) in zip(labels,indices)))
            if sign:
                acc[key] += a*sign*(-1)**sum(mask)
    return T.fin(acc)


def smooth(T, p):
    # normal.gauge uses -D chi. Replace the independent variation jet by
    # a ghost jet with the opposite sign and reinsert it at the far left.
    g = gauge(unpack(p))
    out = defaultdict(F)
    for kind in ("b","c"):
        for ((color,r,t),rest), c in g["connection_"+kind].items():
            key, sign = signed((("c",color,r,t),)+rest)
            if sign:
                out[key] -= sign*c
    assert convert(T, out) == T.q0(p)
    return [len(g["connection_"+k]) for k in ("b","c")]


def scalar(T, p):
    assert not T.rotation(p,0) and not T.rotation(p,1)
    assert all(i+j or label[0] == "b" for w in p for label,i,j in w)
    assert all(i+j or label[0] == "b" for w in T.q0(p) for label,i,j in w)


def main():
    root = Path(sys.argv[1])
    sys.path.insert(0, str(root.resolve()/"checks"))
    from su2_boundary import PureSU2
    T = PureSU2()
    with ZipFile(root/"artifacts/nonperturbative-certificates.zip") as z:
        raw = z.read("rational_c4/C2_complete_exact.json")
        assert sha256(raw).hexdigest() == DIGEST
        src = json.loads(raw)["polynomials"]
    m1, m0 = [convert(T,read(src[key])) for key in ("partner_Nb1","partner_Nb0")]
    assert len(T.q0(m0)) == 651 and not T.q0(m1)
    assert not T.add(T.q0(m0),T.qn(1,m1))
    for p in (m1,m0):
        scalar(T,p)
        smooth(T,p)

    coeff = json.loads(Path(__file__).with_suffix(".json").read_text())
    columns, terms = [], []
    for code, c in coeff.items():
        p = graph(T,code)
        scalar(T,p)
        col = T.qn(1,p)
        scalar(T,col)
        assert all(len(w)==5 and all(l.startswith("c") for l,i,j in w)
                   and sum(i for l,i,j in w)==sum(j for l,i,j in w)==5 for w in col)
        columns.append(col)
        terms.append(T.scale(p,F(c)))
    rank = solve(columns,[F(0)]*len(columns))[1]
    assert rank == len(coeff) == dimension(10,5,0,5) == 22
    print("Q1 graph rank and target dimension",rank,flush=True)
    u = T.add(*terms)
    assert T.qn(1,u)==m0 and not T.qn(2,u)
    new = T.add(m1,T.scale(T.q0(u),-1))
    assert not T.q0(new) and not T.qn(1,new) and not T.qn(2,new)
    assert len(u)==1384 and len(new)==851 and convert(T,unpack(new))==new
    assert all(w[0][1]+w[0][2] <= 1 and w[0][0].startswith("b")
               and len(w)==6 and all(l.startswith("c") for l,i,j in w[1:]) for w in new)
    test = (("bh1",0,0),("ch1",0,1),("ch1",0,2),("ch1",1,0),("ch1",1,1),("ch1",2,0))
    assert new[test] == m1[test] == -60
    scalar(T,new)
    conn = smooth(T,new)
    response = vary(unpack(new))
    print("primitive, partner, Cartan coefficient",len(u),len(new),new[test])
    print("smooth connection b,c",*conn,"elementary tensor",len(response))
    minimal(T)
    if len(sys.argv)>2:
        out = Path(sys.argv[2])
        out.mkdir(exist_ok=True,parents=True)
        for name,p in [("primitive",unpack(u)),("partner",unpack(new)),("elementary",response)]:
            data = [[str(c),w] for w,c in sorted(p.items())]
            (out/(name+".json")).write_text(json.dumps(data,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
