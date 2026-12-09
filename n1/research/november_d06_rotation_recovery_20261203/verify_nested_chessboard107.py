"""Exact finite accounting for two chessboards. No sampling; not a Wilson limit proof."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

def cell(x, shift, w, n): return ((x-shift)%n)//w
def same_interval(x, shift, w, n): return cell(x,shift,w,n)==cell((x+1)%n,shift,w,n)
packed=mirror=phases=0
# arbitrary shifted, torus-wrapping native and micro grids; odd L included
for N,L in ((12,3),(12,6),(20,5),(24,4),(28,7),(36,9),(48,6),(60,5),(60,10)):
    assert N%4==0 and N%(2*L)==0
    for offset in range(2):
        lo=[j for j in range(N) if (j-offset)%2==0]
        for x in lo:
            assert sum(same_interval(x,t,L,N) for t in range(L))==L-1
            for o in range(L):
                good={a for a in lo if same_interval(a,o,L,N)}
                for j in range(N//L):
                    cut=o+j*L
                    y=(2*cut-2-x)%N
                    assert y in lo and (x in good)==(y in good)
                    assert {(2*cut-1-z)%N for z in (x,(x+1)%N)}=={y,(y+1)%N}
                    mirror+=1
        for o in range(L):
            # Disseminate arbitrary designated native cell to all copies in one dimension.
            internal=[x for x in lo if cell(x,o,L,N)==0 and same_interval(x,o,L,N)]
            copies=[]
            for j in range(N//L):
                cp=[(o+j*L+((x-o)%N if j%2==0 else L-2-(x-o)%N))%N for x in internal]
                assert len(cp)==len(internal)
                assert all(x in lo and same_interval(x,o,L,N) and cell(x,o,L,N)==j for x in cp)
                copies+=cp
            assert len(copies)==len(set(copies))
            packed+=1
for axis in combinations(range(4),2):
    for origin in product(range(2),repeat=4):
        assert sum(all((origin[i]-u[i])%2==0 for i in axis)
                   for u in product(range(2),repeat=4))==4
        phases+=1
assert sum(2**(4-2) for _ in combinations(range(4),2))==24
# Joint-price interpolation includes d=0 and densities on both sides of switch.
prices=0
for c,C,V,M,d,B in product((F(1,7),F(3,2),F(9)),(F(1,9),F(4),F(51)),
                              (F(32),F(240)),(F(1),F(8)),(F(0),F(1),F(12),F(100)),
                              (F(1,16),F(19),F(322))):
    th=c/(2*(C+c))
    a,b=-c*V,C*V-B*d*M/4
    assert min(a,b)<=(1-th)*a+th*b==-c*V/2-th*B*d*M/4
    prices+=1
# The three-label sum is exactly the binomial cost, not an implicit error per set.
board=0
for M in range(1,8):
    for q in (F(0),F(1,23),F(1,7)):
        d=[(j*j+2)%5 for j in range(M)]
        r=F(2,9)
        total=sum(prod((1 if i==0 else q)*r**d[j] for j,i in enumerate(types))
                  for types in product(range(3),repeat=M))
        assert total==(1+2*q)**M*r**sum(d)
        board+=1
print(f'PASS: {mirror} reflected microintervals, {packed} full native disseminations, '
      f'{phases} face offset/orientation cases, {prices} exact two-price bounds, '
      f'{board} three-label partition identities')
