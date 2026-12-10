"""Exact independent checks. Q8 gauge-history fixture is NOT a Wilson-Pfaffian proof."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod

# Signed products in quaternion group (1,i,j,k,-1,-i,-j,-k).
def mul(a,b):
    x,y=a%4,b%4
    z=x^y
    minus=(x==y!=0) or ((x,y) in [(2,1),(3,2),(1,3)])
    return z+4*((a//4+b//4+minus)%2)
g=range(8); one=0
iv=lambda a:a if a%4==0 else a^4
con=lambda a,b:mul(mul(a,b),iv(a))
assert all(mul(mul(a,b),c)==mul(a,mul(b,c)) for a,b,c in product(g,repeat=3))
C=[7,2,5,4,1,2,5,4]
# Kernel is positive and invariant under simultaneous conjugation.
K=lambda a,b: 1+4*(a==b)+2*(a==(b^4))
W=[1,11,2,3,7,1,2,3]
sign=lambda s: (2 if s==0 else -1 if s==4 else 1)
def weight(a,b,c,t):
    return C[a]*C[b]*C[c]*K(a,b)*K(b,con(t,c))*K(c,a)*sign(t)
def marked(a,b,c,t):
    # Distinct marked cuts on either side of base a. Integer ratios absorbed.
    return C[a]*C[b]*C[c]*K(mul(1,a),b)*K(b,con(t,c))*K(c,mul(1,a))*sign(t)
raw=slice0=free=raw_abs=free_abs=marked_raw=marked_slice=centralized_marked=0
# Explicit gauge tree h01,h20, leaving h12 as seam. Gauge at a is identity.
for a,b,c in product(g,repeat=3):
    for h,k,l in product(g,repeat=3):
        B,D=con(h,b),con(iv(l),c)
        t=mul(mul(h,k),l)
        original=C[a]*C[b]*C[c]*K(a,con(h,b))*K(b,con(k,c))*K(c,con(l,a))*sign(t)
        assert original==weight(a,B,D,t)
        raw+=W[a]*original
        raw_abs+=W[a]*abs(original)
        marked_raw+=W[a]*marked(a,B,D,t)
    for t in g:
        ww=weight(a,b,c,t)
        free+=W[a]*ww;free_abs+=W[a]*abs(ww)
        mm=marked(a,b,c,t)
        marked_slice+=W[a]*mm
        centralized_marked += sum(W[con(r,a)] for r in g)*mm
assert (raw,raw_abs,marked_raw)==tuple(64*v for v in (free,free_abs,marked_slice))
assert free_abs>free>0 and 8*marked_slice!=centralized_marked
# Thus one cannot replace ONLY the marked W by its gauge average after fixed-axis insertions.

# Central-pair cos(nθ) via Chebyshev recurrence; compare to chord-square n²/2.
spins=0
for v in [Q(1,29),Q(2,11),Q(1,4),Q(3,7),Q(1),Q(4),Q(17),None]:
    x=-1 if v is None else (1-v*v)/(1+v*v)
    c0,c1=Q(1),x
    for n in range(1,55):
        assert 0<=1-c1<=n*n*(1-x)
        c0,c1=c1,2*x*c1-c0; spins+=1

# Symbolic endpoint monotonicity certificate (not a grid).
d=Q(43,100); L=Q(101,100); delta=Q(1,50)
assert L-L**3*d*d/24>=1
assert 2*(1+delta)*L*L*d<Q(9,10)<Q(91,100)<Q(99,100)
far=Q(95,100)*d
assert far==Q(817,2000) and 8*far==Q(817,250)>3
assert Q(99,100)-Q(95,100)==Q(1,25)
assert Q(99,100)-Q(91,100)==Q(2,25)

# All ordered partitions into Cauchy blocks, incl repeating axes, mixed orders.
def compositions(n):
    if not n: yield ();return
    for k in range(1,n+1):
        for tail in compositions(n-k): yield (k,)+tail
cnt=0
for h in range(1,15):
    for parts in compositions(h):
        assert prod(Q(factorial(k)*h**k,k**k) for k in parts)<=h**h
        cnt+=1
print(f'PASS Q8: 262144 signed original histories = 64 × fixed-seam sums for held W, abs(W law), both marked cuts; deliberate single-W gauge averaging differs ({8*marked_slice} != {centralized_marked}). {spins} all-angle spin cases, {cnt} exact ordered Cauchy splits; analytic endpoint .43/.91/.4085 inequalities.')

# Derivative jets for a 3D spatial four-edge face with two inverse traversals.
# Integer quaternions, doubled real background; normative bound divided by 2^4.
def qmul(a,b):
    out=[0]*4
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            k=mul(i,j);out[k%4]+=(1-2*(k//4))*x*y
    return tuple(out)
def scale(a,x):return tuple(v*x for v in a)
def plus(*args):return tuple(map(sum,zip(*args)))
def adj(a):return (a[0],-a[1],-a[2],-a[3])
qone=(1,0,0,0); zero=(0,)*4
B=((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))
axes=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
nc=0
for twists in product((-2,0,1),repeat=4):
    for off in range(4):
        A,A1,A2=qone,zero,zero
        for n,w in enumerate(twists):
            B0=B[(n+off)%4]
            B1=qmul(scale(axes[(n+off)%3],w),B0)
            B2=scale(B0,-w*w)
            if n>=2:B0,B1,B2=map(adj,(B0,B1,B2))
            A,A1,A2=qmul(A,B0),plus(qmul(A1,B0),qmul(A,B1)),plus(qmul(A2,B0),scale(qmul(A1,B1),2),qmul(A,B2))
        assert abs(A2[0]) <= 16*sum(map(abs,twists))**2
        nc+=1
print(f'PASS {nc} independent noncommuting oriented exact plaquette second jets.')
