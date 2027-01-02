"""Finite exhaustive diagnostic of actual coordinate-order geometry.
This checks the literal edge base/order and exact five-coordinate count;
it is not a numerical gauge history or proof of an analytic source cap.
"""
from collections import Counter
from itertools import product
from math import prod

def edges(x,z):
    here=list(z)
    for axis in range(4):
        while here[axis] != x[axis]:
            delta=1 if x[axis]>here[axis] else -1
            dest=here.copy()
            dest[axis]+=delta
            base=here if delta==1 else dest
            yield (tuple(base),axis,delta)
            here=dest
    assert tuple(here)==x

def key(x,z,a):
    return (x[a],z[a],*(z[i] if i<a else x[i] for i in range(4) if i!=a))

def verify(m):
    points=list(product(range(m),repeat=4))
    hit=Counter()
    for x in points:
        for z in points:
            seen=set()
            for (w,a,sign) in edges(x,z):
                assert min(x[a],z[a])<=w[a]<max(x[a],z[a])
                assert all(w[i]==(x[i] if i<a else z[i]) for i in range(4) if i!=a)
                coords=key(x,z,a)
                rebuilt_x=list(w); rebuilt_z=list(w)
                rebuilt_x[a],rebuilt_z[a]=coords[:2]
                for i,k in zip((i for i in range(4) if i!=a),coords[2:]):
                    (rebuilt_z if i<a else rebuilt_x)[i]=k
                assert (tuple(rebuilt_x),tuple(rebuilt_z))==(x,z)
                assert (w,a) not in seen
                seen.add((w,a))
                hit[w,a]+=1
            # Shift a lifted box across all four physical seams.
            n=m+1
            offs=(-1,-m,2*n-1,-2*n)
            p=lambda q: tuple(q[i]+offs[i] for i in range(4))
            sx,sz=p(x),p(z)
            actual_sign=prod(-1 if w[a]%n==n-1 else 1
                             for w,a,_ in edges(sx,sz))
            expect=-1 if sum(sx[i]//n-sz[i]//n for i in range(4))%2 else 1
            assert actual_sign==expect
    for w in points:
        for a in range(4):
            assert hit[w,a]==2*(w[a]+1)*(m-w[a]-1)*m**3
            assert hit[w,a]<=m**5
    return len(points)**2, sum(hit.values()), max(hit.values(),default=0)

if __name__=="__main__":
    tot=[0,0]
    for m in (2,3,4):
        p,e,b=verify(m)
        print(f"m={m}: {p} ordered pairs, {e} literal signed edge traversals, maximum {b} <= {m**5}")
        tot[0]+=p;tot[1]+=e
    print(f"PASS {tot[0]} ordered pairs; {tot[1]} edge traversals; exact edge multiplicities and endpoint AP signs.")
