"""Exact finite checks of the AP normalization, localization and signed origin."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
import sympy as sp


def free_orbits():
    # N=4. Fundamental tau_3 rotations through 0 or pi/(2N) per direction.
    # Neutral momenta stay AP. In rotated directions the charged polarizations
    # have opposite unit shifts in the numerator of pi*(2j+1)/4.
    c = [1, sp.sqrt(2)/2, 0, -sp.sqrt(2)/2, -1, -sp.sqrt(2)/2, 0, sp.sqrt(2)/2]
    sites = list(product(range(4), repeat=4))
    groups = []
    for twists in product((0,1),repeat=4):
        labels = Counter()
        for a in (-1,0,1):
            for k in sites:
                labels[tuple(sorted((2*v+1+a*t)%8 for v,t in zip(k,twists)))] += 4
        groups.append(labels)
    heights = {}
    for key in set().union(*groups):
        m = 3-sum(c[i] for i in key)
        L = 1+m
        s2 = sp.expand(m*m + sum(1-c[i]**2 for i in key))
        assert s2 >= 1 and s2 <= 49
        # A=(1+m/sqrt(s2))/2. Form identity via coefficient comparison.
        z = sp.Symbol("z")
        assert sp.simplify(2*z*(1+m/z)/2 + 1-z-L)==0
        def below(t2):
            return m <= 0 and m*m >= (1-2*t2)**2*s2
        heights[key] = tuple(bool(below(v)) for v in
                             [0, F(1,16), F(1,4), F(1,2)])
    count = 0
    for i,g in enumerate(groups):
        assert sum(g.values())==12*4**4
        for j in range(4):
            rank = sum(v for k,v in g.items() if heights[k][j])
            if j==0:
                assert rank == (8 if i==15 else 0)
            assert rank%4==0
            for radius in range(1,5):
                volume=sum(sum(min(v,4-v) for v in pos)<=radius for pos in sites)
                trace=F(rank*volume,4**4)
                assert trace<=12*volume and trace<=rank
                count+=1
    return count


def shell_steps():
    n=0
    for p,r,e,z in product(range(1,6),range(1,8),range(4),range(5)):
        y=p*z//r+e
        x=p*y//r+e
        w=p*x//r+e
        assert r**3*w<=p**3*z+(p*p*r+p*r*r+r**3)*e
        for k in range(11):
            g=[z//4**i+e for i in range(k)]
            assert sum(g)<=2*z+k*e
            n+=1
    return n


def signed():
    # Unequal correlated string laws. No identification with an interacting gauge integral.
    count=0
    for length in (5,7):
        sites=list(range(length))
        fields=[(i,j) for i in sites for j in range(3)]
        def weight(y):
            return F(1+y[1]+(y[0]*y[1])%4)
        def occ(x,i):
            return (1+(i-x[0])%length+x[1])%4
        def tau(y,i):
            return F((i-y[0])%length==0,2)+F(1,2*length)
        def close(i,j,r):
            return min((i-j)%length,(j-i)%length)<=r
        def collision(x,y):
            return sum((occ(x,i)-occ(y,i))%2==0 for i in sites)
        for m in (0,1,2):
            law={(x,y):weight(y)*prod(F(2*(collision(x,y)-a),length-a)
                                     for a in range(m)) for x,y in product(fields,repeat=2)}
            total=sum(law.values())
            def E(fn):
                return sum(fn(x,y)*p for (x,y),p in law.items())/total
            for r in range(1,1+length//2):
                b=sum(close(0,j,r) for j in sites)
                def paired(x,y):
                    return sum(tau(y,i)*sum(occ(x,j) for j in sites if close(i,j,r))
                               for i in sites)
                def charge(x):
                    return sum(occ(x,j) for j in sites)
                if m==0:
                    assert E(paired)==F(b,length)*E(lambda x,y:charge(x))
                if r==length//2:
                    assert E(lambda x,y:paired(x,y)-paired(y,y))==E(
                        lambda x,y:charge(x)-charge(y))
                for y in fields:
                    L=[sum(tau(y,i) for i in sites if close(i,j,r)) for j in sites]
                    assert sum(L)==b
                    assert sum(L[j]*occ(y,j) for j in sites)==paired(y,y)
                    for H in [F(1,4),F(1,2),F(3,4)]:
                        bad=sum(L[j]*occ(y,j) for j in sites if L[j]>H)
                        assert paired(y,y)<=bad+H*charge(y)
                        count+=1
    return count


if __name__=='__main__':
    print('Flat AP ball traces, scalar shell tests, marked-site allocations',
          free_orbits(),shell_steps(),signed())
