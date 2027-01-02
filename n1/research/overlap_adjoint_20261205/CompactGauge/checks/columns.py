"""Exhaust small support enlargements and check filtered and diagonal lifts."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import ident, mul, add, scale, kron


def union(sets):
    u=0
    for v in sets:
        u|=v
    return u


def packed(flags,regular,exceptional):
    # Vertices carry old support, new support, old assignment (zero if missing).
    for edges in product((0,1),repeat=len(regular)):
        if any(not missing and y&flags for (_,y,_),missing in zip(regular,edges)):
            continue
        entries=list(exceptional)+[v for v,m in zip(regular,edges) if m]
        valid=True
        while entries and valid:
            group=[entries.pop()]
            y=group[0][1]
            while any(v[1]&y for v in entries):
                i=next(i for i,v in enumerate(entries) if v[1]&y)
                group.append(entries.pop(i))
                y|=group[-1][1]
            assigned=union(v[2] for v in group)
            valid=bool(assigned and flags&y==assigned)
            for old,new,j in group:
                if j:
                    valid &= old&assigned==j
                else:
                    valid &= not old&assigned and bool((new&~old)&assigned)
        if valid:
            yield edges


def flags():
    count=lost=shared=multi=0
    # The assignment can be a strict subset of its old support.
    covers=[(x,y,0) for x in range(1,8) for y in range(1,8) if x&y==x]
    for d in range(8):
        split=[(b,b,b) for b in (1,2,4) if b&d]
        options=[split]
        if d:
            options.extend([[(d,d,d)],[(d,7,d)],[(7,7,d)]])
            if len(split)>1:
                options.append([(b,7,b) for b,_,_ in split])
        for exc,reg in product(options,product(covers,repeat=2)):
            expect=all(not x&d for x,_,_ in reg)
            ways=list(packed(d,reg,exc))
            assert len(ways)==int(expect)
            if expect:
                assert ways[0]==tuple(int(bool(y&d)) for _,y,_ in reg)
                lost+=int(any(ways[0]))
                shared+=int(bool(reg[0][1]&reg[1][1]&d))
                multi+=int(any((y&d).bit_count()>1 for _,y,_ in reg))
            count+=1
    assert min(shared,multi)>0
    return count,lost,shared,multi


def spin():
    # Jet change with chirality exchange. Truncate by TOTAL degree on two tests.
    n=5
    derivative=[[j if i+1==j else 0 for j in range(n)] for i in range(n)]
    h=kron(derivative,[[0,2],[-3,0]])
    H=add(ident(2*n),h)
    powers=[ident(2*n)]
    for _ in range(1,n):
        powers.append(mul(powers[-1],scale(h,-1)))
    assert mul(H,add(*powers))==ident(2*n)
    a=kron(H,H)
    degrees=[i//2+j//2 for i,j in product(range(2*n),repeat=2)]
    for i,row in enumerate(a):
        for j,v in enumerate(row):
            if v:
                assert (degrees[i]<degrees[j] or (i==j and v==1))
    # Minimal cyclic integer-charge filter, independently of mod 2 h-dual.
    for k in range(11):
        for p,q in product(range(-k,k+1,2),repeat=2):
            assert ((p-q)%(2*k+1)==0)==(p==q)
    assert 4%4==0 and 4%6==4 and comb(4,3)==4
    assert 4*20+16*6+comb(6,3)+4-4*24==104
    assert 4*40+comb(16,2)+6*20+6*10+36-4*85+6*6==192


def diagonal():
    # Compare the coefficient of every ordinary mixed derivative after
    # restriction via words against the multinomial factor in the lift.
    hits=0
    for k in (1,2,3):
        for h in range(5):
            for axes in product(range(2),repeat=h):
                counts={}
                for slots in product(range(k),repeat=h):
                    key=tuple(sum((i,j)==(x,y) for x,y in zip(slots,axes))
                              for i,j in product(range(k),range(2)))
                    counts[key]=counts.get(key,0)+1
                for key,c in counts.items():
                    assert c*prod(factorial(x) for x in key)==prod(
                        factorial(axes.count(i)) for i in (0,1))
                    hits+=1
    # Different order, noncommuting contact maps, and different scale factors.
    factors=[];inverses=[]
    for R,b,t in ((3,5,6),(9,6,8),(27,8,10)):
        d,e=Q(1, R**4),Q(t*t,b*b*R**4)
        u,v,z=Q(t,b),Q(2*b,t),Q(1,R)
        factors.append(scale([[u*d,z*e],[0,v*e]],R**4))
        inverses.insert(0,scale([[1/(u*d),-z/(u*v*d)],[0,1/(v*e)]],Q(1,R**4)))
    assert mul(*factors,*inverses)==ident(2)
    assert mul(*factors,*reversed(inverses))!=ident(2)
    return hits


if __name__=='__main__':
    print("support, lost without correction, shared, multiple",flags())
    spin()
    print("degree-filtered tests and SU(3) dimensions pass")
    print("diagonal derivative coefficients",diagonal())
