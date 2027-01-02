"""Exact noncommuting loops, graph images and single-use tests."""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import ident, mul, tr, det
from means import route,use


def bonds(path):
    for x,i,l,h in path:
        for u in range(min(0,l),max(0,l)):
            yield (x[:i]+(x[i]+u,)+x[i+1:],i),1 if l>0 else -1


def loops():
    c=Q(10**8-1,10**8+1)
    s=Q(2*10**4,10**8+1)
    g=[[c,s,0],[-s,c,0],[0,0,1]]
    z=[[1,0,0],[0,c,s],[0,-s,c]]
    assert det(g)==det(z)==1 and mul(g,tr(g))==ident(3)
    assert mul(g,z)!=mul(z,g)
    def octet(v):
        return sum(v[j][j] for j in range(3))**2-1
    assert 0<8-octet(g)<Q(1,240)**2
    assert octet(mul(z,g,tr(z)))==octet(g)
    origin=(0,)*4
    path=route(origin,81,0)
    edges=list(bonds(path))
    assert Counter(e for e,orientation in edges)[(origin,0)]==4
    vals={(origin,0):g,(origin,1):z}
    def transport(path):
        v=ident(3)
        for e,o in bonds(path):
            w=vals.get(e)
            if w:
                v=mul(v,w if o==1 else tr(w))
        return v
    v=transport(path)
    assert v==mul(g,g,g,g)
    # Each path to a descendant includes all actual earlier loops.
    for x in product(range(3),repeat=4):
        r=transport(route(x,81,0))
        b=transport(route(x,3,0))
        assert mul(r,tr(b))==mul(g,g,g)
    # A private leaf with one short Q and one solved long product.
    # Enumerate a noncommutative finite Haar example with repeated reads.
    group=[list(p) for p in permutations(ident(3))]
    known=group[1]
    x=group[2]
    before=Counter()
    after=Counter()
    def observe(a,b,w):
        return tuple(tuple(tuple(row) for row in m) for m in (a,b,w))
    for rot,long in product(group,repeat=2):
        a=mul(known,tr(rot))
        b=mul(rot,long)
        w=mul(a,b,tr(b),rot,x,tr(a),a)
        before[observe(a,b,w)]+=1
    for a,b in product(group,repeat=2):
        rot=mul(tr(a),known)
        after[observe(a,b,mul(a,b,tr(b),rot,x,tr(a),a))]+=1
    assert before==after and len(before)==36


def tests():
    count=triples=0
    for x in product(range(9),repeat=4):
        centered=route(x,9,0)
        for u in (1,3):
            if x[0]//u%3==2:
                root=[t//(3*u)*3*u for t in x]
                for j in range(u):
                    p=tuple(t+u+j*(i==0) for i,t in enumerate(root))
                    assert sum(use(r,p) for r in centered)==1
                    count+=1
    # Upper and lower unrestricted digits on axes 1, 3 and 4.
    for values in product(range(3),repeat=6):
        site=tuple(9*top+6+low for top,low in
                   [(values[0],values[1]),(2,2),(values[2],values[3]),
                    (values[4],values[5])])
        paths=[route(site,27,m) for m in range(3)]
        for mode in range(3):
            point=next(p for p,i,l,h in paths[mode] if h==3 and i==0 and
                       p[0]+l==site[0]//3*3)
            point=(site[0]//3*3-2,)+point[1:]
            assert point[1] not in (0,site[1])
            assert [sum(use(r,point) for r in path) for path in paths]==[
                int(i==mode) for i in range(3)]
            triples+=1
    return count,triples


def exponents():
    e=Q(1,10**9)
    p=Q(3,2)-e
    assert 2*p*Q(6,5)<4
    assert Q(1,15360)-Q(5,10**6)-e>Q(1,30000)
    assert Q(13,100)+p/2<Q(88,100)
    assert Q(2,100*10**6)>3*e
    assert -1+Q(124,25)-Q(1,40)-Q(7,2)==Q(87,200)>Q(2,5)
    assert Q(1,80)-Q(1,1000)>Q(1,100)
    assert 2*Q(1,6)+Q(3,2)-2<0
    assert Q(4,100)<Q(1,6)<Q(1,5)<Q(1,2)
    assert Q(3,2)-2+Q(1,5)<0
    for i,j in product(range(7),repeat=2):
        a,b=3**i,3**j
        assert sum(3**(k-1) for k in range(1,min(i,j)+1))==Q(min(a,b)-1,2)


if __name__=="__main__":
    exponents()
    loops()
    print(tests(),"single-use and mixed triples, repeated SU(3) loops and joint law passed.")
