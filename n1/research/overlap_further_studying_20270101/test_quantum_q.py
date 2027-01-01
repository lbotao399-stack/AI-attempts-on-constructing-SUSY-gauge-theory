"""Full incoming check of the SU(2) first-arrow functional and fan comparison."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
from itertools import product
import json
from pathlib import Path
import sys
from zipfile import ZipFile

import quantum_q as Q
from detector import HASHES, solve
from normal import DIGEST, read
from partner import COLORS, LABELS, convert, graph, scalar
from upper import odd

HERE = Path(__file__).resolve().parent


def examples(T,root):
    with ZipFile(root/"artifacts/nonperturbative-certificates.zip") as z:
        raw = z.read("rational_c4/C2_complete_exact.json")
        assert sha256(raw).hexdigest() == DIGEST
        src = json.loads(raw)["polynomials"]
    get = lambda key: convert(T,read(src[key]))
    m1,m0 = get("partner_Nb1"),get("partner_Nb0")
    coeff = json.loads((HERE/"partner.json").read_text())
    a = Q.plus(*[(F(c),graph(T,code)) for code,c in coeff.items()])
    p = Q.plus((1,m1),(-1,Q.fan(0,a)))
    x = [get("C2_Nb"+str(i)) for i in (2,1,0)]
    # Different source normalizations in the two pinned certificates.
    from su2_boundary import RationalWitness
    name = "full_hidden_product_exact"
    with ZipFile(root/"artifacts/nonperturbative-certificates.zip") as z:
        data = z.read("rational_c4/"+name+".pkl")
        assert sha256(data).hexdigest()==HASHES[name]
        full = RationalWitness(BytesIO(data)).load()
    assert list(full["C2"])==[Q.plus((2,a)) for a in x]
    assert Q.plus((2,full["C0"]))==get("C0")
    from secondary import prep
    assert prep()==(get("C0"),get("x2"),*x)
    return p,m1,m0,x


def incoming_dim(b):
    # One symmetric triplet for each b-jet, exterior triplets for ghost jets.
    states = Counter({(0,0,0,0):1})
    for i in range(1,7):
        for j in range(1,6):
            for z in (-1,0,1):
                new = states.copy()
                for (m,x,y,l),v in states.items():
                    for k in range(1,b-m+1):
                        if x+i*k<=6 and y+j*k<=5:
                            new[m+k,x+i*k,y+j*k,l+z*k] += v
                states = new
    def weight(w,z):
        return sum(v*odd(10-i-j,4,w-j,z-u) for (m,i,j,u),v in states.items() if m==b)
    return weight(5,0)-weight(5,1)-weight(4,0)+weight(4,1)


def colors6(t):
    def tr(a,b,inv=False):
        if a==b=="H":
            return F(1,2) if inv else 2
        return int({a,b}=={"E","F"})
    for x,y,z,w,v,u in product(COLORS,repeat=6):
        if t==0:
            c = tr(x,y,True)*tr(z,w)*tr(v,u)
        else:
            c = int(x==z and y==w)*tr(v,u)
        if c:
            yield tuple(("b" if k<2 else "c")+LABELS[l]
                        for k,l in enumerate([x,y,z,w,v,u])),c


def generate(code):
    t = int(code[0])
    edges = list(zip(map(int,code[1::2]),map(int,code[2::2])))
    acc = defaultdict(F)
    for mask in product((0,1),repeat=3):
        indices = [[0,0] for _ in range(6)]
        for bit,(i,j) in zip(mask,edges):
            indices[i][bit]+=1
            indices[j][1-bit]+=1
        for labels,a in colors6(t):
            key,sign = Q.canonical(tuple((l,i,j) for l,(i,j) in zip(labels,indices)))
            if sign:
                acc[key] += a*sign*(-1)**sum(mask)
    return {w:c for w,c in acc.items() if c}


def incoming(T,x):
    codes = ["0022345","1020345","1022345","1023445","1032345",
             "1032445","1042435","1232445","1242435"]
    dims = [incoming_dim(b) for b in range(4)]
    assert dims==[10,36,9,0]
    basis = [generate(code) for code in codes]
    assert solve(basis,[F(0)]*9)[1]==dims[2]
    columns,first,second = [],[],[]
    for p in basis:
        scalar(T,p)
        assert all(Q.grade(w)==(5,5,4) for w in p)
        d0,d1 = Q.fan(0,p),Q.plus((-2,Q.fan(1,p)))
        assert d0==T.q0(p) and d1==T.qn(1,p)
        columns.append(d0)
        first.append(d1.get(Q.CARTAN,0))
        second.append(6*(d0.get(Q.MIXED,0)-d0.get(Q.REPEATED,0)))
        assert first[-1]+second[-1]==0
        assert not Q.iterate(Q.action(p,x),x)
    assert solve(columns,[F(0)]*9)[1]==2 and any(first)
    print("incoming scalar dimensions at b=0,1,2,3",dims)
    print("tree rank at b=2",2,"triangle Cartan row",first)
    print("tree correction row",second)


def cross(T):
    for order in range(5):
        for labels in [("be12","be21","bh1","bh1","be12"),
                       ("ce12","be21","bh1","be12","bh1"),
                       ("bh1",)*5]:
            w = tuple(sorted((l,int(i==0 and order<=2),0)
                             for i,l in enumerate(labels[:order+1])))
            a = Q.plus(((-2)**order,Q.fan(order,{w:F(1)})))
            assert a and a==T.qn(order,{w:F(1)})
    print("independent Wick comparison on 15 active words through order four PASS")


def spectators(p,x2):
    b = {(("be12",0,0),("be21",0,0)):2,(("bh1",0,0),)*2:F(1,2)}

    def multiply(a):
        z = defaultdict(F)
        for w,c in a.items():
            for v,d in b.items():
                key,sg = Q.canonical(w+v)
                z[key] += c*d*sg
        return {w:c for w,c in z.items() if c}

    for j in range(9):
        word = (("bh1",0,0),)*(2*j+2)+(("ch1",0,1),("ch1",1,0))
        assert x2[word]==F(1,2**(j+1))
        assert Q.partner_dual(p)==(int(j==0),0)
        p,x2 = multiply(p),multiply(x2)
    print("source BV spectator coefficients for 0 through 8 even squares PASS")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    root = Path(sys.argv[1])
    sys.path.insert(0,str(root.resolve()/"checks"))
    from su2_boundary import PureSU2
    T = PureSU2()
    p,m1,m0,x = examples(T,root)
    assert [Q.read_polynomial(i) for i in json.loads((HERE/"x.json").read_text())]==x
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text(json.dumps(Q.terms(p))+"\n")
    spectators(p,x[0])
    assert Q.partner_dual(p)==(1,0) and Q.partner_dual(m1)==(1,0)
    assert Q.partner_dual(m0)==(0,0)
    assert not Q.action(p)
    assert Q.action(p,x)=={(1,i):a for i,a in enumerate(x)}
    assert not Q.iterate(Q.action(p,x),x)
    assert Q.iterate({(0,1):m1,(0,2):m0},x)=={(1,i+1):a for i,a in enumerate(x)}
    assert all(Q.partner_dual(a)==(0,0) for a in x)
    assert not Q.iterate({(0,i):a for i,a in enumerate(x)},x)
    print("source terms",len(p),"image terms by loop",list(map(len,x)),"square zero")
    # A weight-zero nonscalar must be projected out.
    nonscalar = Q.rotation(Q.rotation(p,0),1)
    assert not nonscalar
    assert not Q.rotation({Q.CARTAN:F(1)},0)
    for w in [Q.MIXED,Q.REPEATED]:
        y = Q.rotation({w:F(1)},0)
        assert y and not Q.scalar(Q.rotation(y,1))
    incoming(T,x)
    cross(T)


if __name__=="__main__":
    main()
