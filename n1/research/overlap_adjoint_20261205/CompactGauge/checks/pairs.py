"""Integer exterior checks of complete sums, with new rows and missing lines."""
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import hopping, subsets
from matrix import det, sub, tr, mul, kron, ident


def partner(v):
    return [r for i in range(0,len(v),2) for r in (-v[i+1],v[i])]


def columns(w):
    return [r for x in w for r in (x,partner(x))]


def ket(w):
    return {s:det(sub(tr(w),s,range(len(w)))) if w else 1
            for s in combinations(range(8),len(w))}


def word(row,state,adjoint=False):
    out={}
    for i,c in enumerate(row):
        if not c:
            continue
        plus=i<4
        if plus and i%2:
            c=-c
        for s,x in hopping(i^int(plus),plus!=adjoint,state).items():
            out[s]=out.get(s,0)+x*c
    return {s:v for s,v in out.items() if v}


def phi(rows,state):
    def build(i,state,positions):
        if not state:
            return
        if i<0:
            z=state.get((0,1,2,3),0)
            if z:
                yield positions,z
            return
        yield from build(i-1,state,positions)
        yield from build(i-1,word(rows[i],state),(i,)+positions)
    return dict(build(len(rows)-1,state,()))


def wedge(v,t):
    out={}
    for i,c in enumerate(v):
        for p,x in t.items():
            if c and i not in p:
                q=tuple(sorted(p+(i,)))
                out[q]=out.get(q,0)+(-1)**sum(j<i for j in p)*c*x
    return {p:x for p,x in out.items() if x}


def complete(t,S,sgn):
    return t.get(tuple(v for j in S for v in (2*j,2*j+1)),0)*prod(sgn[j] for j in S)


def norms():
    matrix=[[2,1,-1,0,0,0,0,0],[0,2,1,-2,0,0,0,0],
            [0,0,0,0,1,-1,2,1],[0,0,0,0,-2,-1,1,1],
            [1,0,1,0,0,0,0,0],[0,0,0,0,1,0,-1,0]]
    sgn=(1,1,-1,-1,1,-1)
    w=columns([[1,1,0,-1,1,0,1,0],[1,-1,1,0,0,2,0,1],
               [0,1,0,1,1,-1,0,1],[2,-1,0,1,1,2,1,0]])
    assert det(w)>0
    rows=columns(matrix)
    count=gap=0
    for W in [w[:2*k] for k in range(5)]+[ident(8)[2:6]]:
        state=ket(W)
        t=phi(rows,state)
        # Compare as polynomials in six independent strengths.
        left={}
        for p,c in t.items():
            mon=tuple(sum(i//2==j for i in p) for j in range(6))
            left[mon]=left.get(mon,0)+c*c
        right={}
        for x in subsets(6):
            u=complete(t,x,sgn)
            assert u>=0
            if not u:
                continue
            for y in subsets(6):
                v=complete(t,y,sgn)
                if v:
                    mon=tuple(int(j in x)+int(j in y) for j in range(6))
                    right[mon]=right.get(mon,0)+u*v
        assert left==right
        count+=len(left)
        # Terms of degree one in each additional strength, original weights one.
        def total(Y):
            return sum(complete(t,x+Y,sgn) for x in subsets(4))
        slots=sum(c*c for p,c in t.items() if all(sum(i//2==j for i in p)==1
                                                   for j in (4,5)))
        assert slots==2*(total((4,5))*total(())+total((4,))*total((5,)))
        gap+=int(slots>2*total((4,5))*total(()))
        core=phi(rows[:8],state)
        for f,sg in ((matrix[4],1),(matrix[5],-1)):
            e=mul([f],tr(rows[:8]))[0]
            one=wedge(e,core)
            two=wedge(e,wedge(partner(e),core))
            direct=phi(rows[:8],word(partner(f),word(f,state,True),True))
            assert two==direct
            assert sum(v*v for v in one.values())==total(())*sg*sum(
                complete(two,x,sgn) for x in subsets(4))
    assert gap
    return count,gap


if __name__=="__main__":
    print(norms(),"strength coefficients and strict missing-partition counterexamples passed.")
