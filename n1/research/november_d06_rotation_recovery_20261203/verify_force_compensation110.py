"""Exact finite disintegration and mixed-grid cross checks; not a Wilson estimate."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod

# All sites, non-divisible tori included, can be assigned either grid as long as
# chosen b < N/8. P' cuts are at midpoints of the variable-length P intervals.
for n in range(40,180):
    for b in range(4, n//8+1):
        k=n//b
        cuts=[j*n//k for j in range(k)]
        other=[(s+(t-s)//2)%n for s,t in zip(cuts,cuts[1:]+[n])]
        dist=lambda x,S: min(min(abs(y-x), n-abs(y-x)) for y in S)
        assert all(max(dist(x,cuts),dist(x,other)) >= (b//2)//2
                   for x in range(n))
print('seamed double-grid cover, exact integer check: pass')

# Bipartite local heat channels on an inhomogeneous nearest-neighbor fine ring.
# Full stellar observation and two different grids; exact finite divergence.
n=12; a,b=2,8; sig=(-1,1); G=((0,4,8),(2,6,10))
groups=[defaultdict(lambda:[0,0,0,0]), defaultdict(lambda:[0,0,0,0])]
rows=[]; total=0
for u in product(sig,repeat=n):
    # positive, not spin-flip invariant to avoid an artificial zero covariance
    w=prod(3+u[i]*u[(i+1)%n] for i in range(n))*prod(3+u[i] for i in range(n))
    base=[]
    for x in (a,b):
        x0,x1=u[x-1],u[x+1]; z=u[x]
        ratio=(F((3-x0*z)*(3-z*x1)*(3-z),(3+x0*z)*(3+z*x1)*(3+z)))
        jnow=4+z+2*x0; jflip=4-z+2*x0
        div=jflip*ratio-jnow
        f=z+2*z*x0+x1
        base.append((f, -2*f-div, jflip*ratio))
    for v in product(sig,repeat=2):
        weight=w*prod(3+v[t]*u[x] for t,x in enumerate((a,b)))
        vals=[]; keys=[]
        for t,x in enumerate((a,b)):
            f,d,c=base[t]
            T=c*(F(3-v[t]*u[x],3+v[t]*u[x])-1)
            dkey=(tuple(u[i] for i in G[t]),v)
            group=groups[t][dkey]
            for j,z in enumerate((1,f,d,T)): group[j]+=weight*z
            vals.append((f,d,T)); keys.append(dkey)
        rows.append((weight,keys,vals))
        total+=weight
for T in groups:
    for key,arr in T.items():
        w,f,d,t=arr
        assert 2*f == -d+t
        T[key]=tuple(F(x,w) for x in (f,d,t))
    
# Check actual far cross, including both orientations and nonzero far signal.
m=[F(0)]*12; raw=p=tt=td=dt=0; local=0
for w,(ka,kb),(A,B) in rows:
    fa,da,ta=groups[0][ka]
    fb,db,tb=groups[1][kb]
    raw+=w*A[0]*B[0]; p+=w*fa*fb; tt+=w*ta*tb
    td+=w*ta*db; dt+=w*da*tb; local+=w*ta*ta
    for i,z in enumerate((A[0],B[0],fa,fb,da,db,ta,tb)): m[i]+=w*z
assert raw==p and m[0]==m[2] and m[1]==m[3]
assert m[6]==m[7]==tt==td==dt==0 and local>0
assert raw*total!=m[0]*m[1]
print('nonzero far covariance preserved across grids; both compensated cross terms and TT zero.')
print('posterior finite-difference Ward in every observed cell; projected T nonzero locally.')
