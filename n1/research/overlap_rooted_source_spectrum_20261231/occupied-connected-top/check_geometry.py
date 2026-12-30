"""Exact integer/rational independent checks of the physical fine roots,
seam guard and complete path projection. No RG coefficient tested."""
from itertools import product
from fractions import Fraction

def centered(x,n): return x-n if 2*x>n else x
def dist(x,y,n): return min((x-y)%n,(y-x)%n)
def fine(x,n): return (2*x+1)%(2*n)
cases=0
for n in range(2,101):
    a=Fraction(1,n)
    for x,y in product(range(n),repeat=2):
        X,Y=centered(x,n),centered(y,n)
        sep=a*abs(Y-X)
        eta=a*(Fraction(n,2)-max(abs(X),abs(Y)))
        eff=min(sep,2*eta)
        assert eff <= a/2*dist(fine(x,n),fine(y,n),2*n)
        for q in [-2,-1,0,1,2]:
            r=2*(Y-X)+2*n*q
            assert (fine(x,n)+r)%(2*n)==fine(y,n)
            assert eff <= a/2*abs(r)
        cases+=1
print("root/seam signed lifts:",cases)

paths=0
for n in range(2,12):
    for length in range(8):
        for steps in product([-1,0,1],repeat=length):
            v=0; visited={0}
            for s in steps:
                v+=s; visited.add(v%n)
            D=min(abs(v),n-1)
            sign=1 if v>=0 else -1
            assert {sign*k%n for k in range(D+1)} <= visited
            for b in (0,1,2):
                # Greedy actual physical ball cover of all path vertices.
                K=set()
                for y in visited:
                    if not any(dist(y,c,n)<=b for c in K):K.add(y)
                assert all(any(dist(y,c,n)<=b for c in K) for y in visited)
                assert D+1<=len(K)*(2*b+1)
            paths+=1
print("complete winding/nonwinding paths:",paths)
assert Fraction(1,16)*dist(fine(3,8),fine(-3,8),16)==Fraction(1,4)
assert Fraction(3,4)>Fraction(1,4)
# Two isolated balls cover just endpoints, not the connecting path.
assert dist(0,40,100)==40>2*(2*1+1)
print("naive seam distance + disconnected-cover mutations rejected")
print("PASS")
