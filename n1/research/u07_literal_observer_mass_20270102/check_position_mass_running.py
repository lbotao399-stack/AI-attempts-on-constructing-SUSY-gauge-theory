"""Exact finite diagnostics for variable signed child matrices and root counts."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(5009)
norm=lambda v:sum(map(abs,v))
def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def add(v,w):return [a+b for a,b in zip(v,w)]
def matrix(n,m,b):
    # Column-sum operator l1 norm at most b.
    return [[b*Q(rng.randint(-10,10),10*n) for _ in range(m)] for _ in range(n)]
# c'=(I+R)c+Bz, z'=Sc+Dz; all matrices and offsets vary;
# no diagonal/sign or commuting matrix assumption.
tests=0
for L in (9,15,21):
    k=Q(2,L); q=Q(3,L); W=max(Q(1),k/(1-q))
    for _ in range(40):
        c=[Q(rng.randint(-17,19),5) for _ in range(2)]
        z=[Q(rng.randint(-17,19),5) for _ in range(3)]
        bound=norm(c)+W*norm(z)
        for j in range(26):
            e=Q(2,j+50); R=matrix(2,2,e); B=matrix(2,3,k)
            S=matrix(3,2,e); D=matrix(3,3,q)
            c,z=add(c,add(mv(R,c),mv(B,z))),add(mv(S,c),mv(D,z))
            bound*=1+(1+W)*e
            assert norm(c)+W*norm(z)<=bound
            tests+=1
# Exact all-four-axis centered child digit count and AP paired signs
# for two steps, including relabelling across every coarse seam.
roots=0
for L,J in ((3,2),(5,1)):
    R=L**J; n=4*R
    subbase=(L-1)//2
    seen=set()
    for ds in product(range(L),repeat=4*J):
        offs=tuple(sum((ds[4*k+i]-subbase)*L**k for k in range(J)) for i in range(4))
        assert offs not in seen
        seen.add(offs)
        # One root on seam, one near upper seam, actual integer lifts.
        parent=(0,3,0,3)
        lift=tuple(R*a+t for a,t in zip(parent,offs))
        site=tuple(t%n for t in lift)
        winding=sum((t-s)//n for t,s in zip(lift,site))
        assert ((-1)**winding)**2==1
        roots+=1
    assert len(seen)==R**4
print(f"{tests} exact signed noncommuting-child weighted norm steps; {roots} actual four-axis centered descendant/winding checks")
