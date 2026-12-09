"""Global exact (rational) quaternion plaquette, two auxiliary square completions,
linear effective staple, and saturated local noise test on a noncommuting torus."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
N=3
P=list(product(range(N),repeat=4))
VEC=(0,0,0,0)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm(a):return dot(a,a)
def bar(a):return (a[0],-a[1],-a[2],-a[3])
def mul(l,r):
    a,b,c,d=l;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def shift(x,i):
    z=list(x);z[i]=(z[i]+1)%N;return tuple(z)
def unit(k):
    j=k%4; sign=(-1)**(k//4);a,b=F(3,5),F(4,5)
    r=[0]*4;r[j]=sign*a;r[(j+1+k//8%3)%4]=b
    return tuple(r)
U={(x,i):unit(19*j+5*i+3) for j,x in enumerate(P) for i in range(4)}
assert all(norm(u)==1 for u in U.values())
J=defaultdict(lambda:VEC);counts=defaultdict(lambda:[0,0])
Sleg=0; Saction=0;cnt=0
for x in P:
    for i,j in combinations(range(4),2):
        paths=[((x,i),(shift(x,i),j)),((x,j),(shift(x,j),i))]
        A,B=[mul(U[e],U[f]) for e,f in paths];Saction+=dot(A,B)
        assert norm(plus(A,B))==2+2*dot(A,B)
        Q=plus(plus(A,B),sc(4,unit(3*cnt+8))) # largest allowed radius
        for k,(e,f) in enumerate(paths):
            u,v=U[e],U[f]; C=mul(Q,bar(v))
            mean=plus(sc(12,u),sc(F(1,12),C))
            assert norm(mean)==144+norm(Q)*F(1,144)+2*dot(Q,mul(u,v))
            T=plus(mean,sc(4,unit(5*cnt+k)))
            l1=sc(12,T);l2=sc(F(1,12),mul(bar(T),Q))
            J[e]=plus(J[e],l1);J[f]=plus(J[f],l2)
            assert dot(T,mean)==dot(l1,u)+dot(l2,v)
            Sleg+=dot(T,mean);counts[e][0]+=1;counts[f][1]+=1
        cnt+=1
assert Sleg==sum(dot(J[e],u) for e,u in U.items())
assert all(counts[e]==[3,3] and dot(J[e],u)>=246 and norm(J[e])<700**2 for e,u in U.items())
print(f'PASS: {cnt} noncommuting SU(2) plaquettes, {2*cnt} ordered Gaussian completions, {len(U)} actual periodic six-staple incidences and bounds; full linear action equality.')
