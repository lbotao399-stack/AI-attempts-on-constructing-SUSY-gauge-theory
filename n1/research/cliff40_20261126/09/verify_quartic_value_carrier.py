"""Exact finite algebra controls for the quartic flat-value carrier.

Coefficients use rational real and imaginary parts.  The tests below use
all-real or all-imaginary polynomials so every coefficient modulus and
every l1 norm is exactly rational.  SO(3) rotations are rational adjoints
of rational unit quaternions, not floating approximate rotations.  The
finite signed-permutation Reynolds example checks only its own finite
average; the actual Haar integral is an analytic source obligation.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

Z=(F(0),F(0)); ONE=(F(1),F(0)); I=(F(0),F(1))
def add(a,b): return a[0]+b[0],a[1]+b[1]
def scale(s,a): return s*a[0],s*a[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a): return a[0],-a[1]
def mag(a):
    assert a[0]==0 or a[1]==0
    return abs(a[0])+abs(a[1])
def clean(a): return {k:v for k,v in a.items() if v!=Z}
def plus(A,B):
    out=dict(A)
    for k,b in B.items(): out[k]=add(out.get(k,Z),b)
    return clean(out)
def times(s,A): return clean({k:scale(s,a) for k,a in A.items()})
def l1(A): return sum(map(mag,A.values()))
def ext(A,B):
    out={}
    for x,a in A.items():
        for y,b in B.items():
            if x&y: continue
            inv=0
            u=x
            while u:
                bit=u&-u
                inv+=(y&(bit-1)).bit_count()
                u-=bit
            t=scale((-1)**inv,mul(a,b))
            out[x|y]=add(out.get(x|y,Z),t)
    return clean(out)

NS=4 # distinct sites, 3 colors, 4 spin components
def var(site,color,spin): return (site*3+color)*4+spin
def unvar(i): return (i//12,(i//4)%3,i%4)
def mono(*g):
    out={0:ONE}
    for k in g: out=ext(out,{1<<k:ONE})
    return out

def transpose(A): return tuple(zip(*A))
def matmul(A,B): return tuple(tuple(sum(a*b for a,b in zip(r,c)) for c in transpose(B)) for r in A)
I3=tuple(tuple(F(i==j) for j in range(3)) for i in range(3))
def rotation(v):
    t=sum(x*x for x in v)
    a=(1-t)/(1+t); b,c,d=(2*x/(1+t) for x in v)
    assert a*a+b*b+c*c+d*d==1
    R=((1-2*(c*c+d*d),2*(b*c-a*d),2*(b*d+a*c)),
       (2*(b*c+a*d),1-2*(b*b+d*d),2*(c*d-a*b)),
       (2*(b*d-a*c),2*(c*d+a*b),1-2*(b*b+c*c)))
    assert matmul(R,transpose(R))==I3
    return R

def poly_sub(A,linear):
    out={}
    for mask,c in A.items():
        t={0:c}
        for k in range(mask.bit_length()):
            if mask&(1<<k):
                t=ext(t,linear(k))
        out=plus(out,t)
    return out

def transport(A,Rs):
    def linear(k):
        site,col,sp=unvar(k)
        return {1<<var(site,row,sp):(Rs[site][row][col],F(0))
                for row in range(3) if Rs[site][row][col]}
    return poly_sub(A,linear)

# Physical spin B= -I_2⊗epsilon with epsilon=[[0,1],[-1,0]].
# Thus columns 0,2 map to + next spin and columns 1,3 to - previous.
# Complex conjugation is anti-linear; degree four gets B^2=(-I)^4=+I.
def reality(A):
    def linear(k):
        site,col,sp=unvar(k)
        return {1<<var(site,col,sp^1):scale(1 if sp%2==0 else -1,ONE)}
    return poly_sub({k:conj(v) for k,v in A.items()},linear)

def reality_sym(A):
    return times(F(1,2),plus(A,reality(A)))

rng=Random(143208)
def rr(): return F(rng.randrange(-7,8),rng.randrange(1,10))
def randrot(): return rotation([rr() for _ in range(3)])
def randpoly(trial):
    phase=ONE if trial%2==0 else I
    return clean({sum(1<<k for k in rng.sample(range(NS*12),4)):scale(rr(),phase)
                  for _ in range(8)})

Ntransport=0
for trial in range(24):
    A=randpoly(trial)
    R=[randrot() for _ in range(NS)]
    B=transport(A,R)
    assert l1(B)<=9*l1(A)
    # Composed operations give ≤81 pointwise; coefficient-sup cost is larger.
    R2=[randrot() for _ in range(NS)]
    C=transport(A,[matmul(S,T) for S,T in zip(R2,R)])
    assert l1(C)<=81*l1(A)
    assert transport(A,[I3]*NS)==A
    assert plus(A,times(-1,transport(A,[I3]*NS)))=={}
    assert reality(reality(A))==A and l1(reality(A))==l1(A)
    S=reality_sym(A)
    assert reality(S)==S and l1(S)<=l1(A)
    # Reality commutes with real color transport in the actual spin/color split.
    assert reality(transport(A,R))==transport(reality(A),R)
    Ntransport+=1

# Tensor l1 factorization and signed exterior collection may strictly
# decrease the result due to repeated-variable annihilation and signs.
for trial in range(64):
    A=times(rr(),mono(var(0,0,0),var(0,1,0)))
    B=times(rr(),mono(var(0,1,0),var(1,2,3)))
    assert ext(A,B)=={}
    assert l1(ext(A,B))<=l1(A)*l1(B)
x=mono(var(0,0,0)); y=mono(var(0,1,0))
assert ext(x,y)==times(-1,ext(y,x))

# Invariant flat reference, with four distinct slots grouped into two
# color contractions.  It is invariant under simultaneous SO(3) rotations.
P={}
for a,b in product(range(3),repeat=2):
    P=plus(P,mono(var(0,a,0),var(1,a,1),var(2,b,2),var(3,b,3)))
assert l1(P)==9
Ngauge=0
for _ in range(8):
    common=randrot()
    assert transport(P,[common]*NS)==P
    path=[I3]+[randrot() for _ in range(NS-1)]
    local=[randrot() for _ in range(NS)]
    # Column substitution convention: a path from anchor to slot transforms
    # as G_slot P_slot G_anchor^T.  The inverse anchor action cancels on P.
    changed=[matmul(matmul(G,A),transpose(local[0])) for G,A in zip(local,path)]
    assert transport(P,changed)==transport(transport(P,path),local)
    Ngauge+=1

# Exact finite Reynolds average over all 24 proper signed permutations.
def parity(p):
    return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
SO=[]
for p in permutations(range(3)):
    for sg in product((-1,1),repeat=3):
        if parity(p)*sg[0]*sg[1]*sg[2]!=1: continue
        SO.append(tuple(tuple(F(sg[j] if i==p[j] else 0) for j in range(3)) for i in range(3)))
assert len(SO)==24 and len(set(SO))==24
for trial in range(6):
    A=randpoly(trial)
    Av={}
    for G in SO: Av=plus(Av,times(F(1,24),transport(A,[G]*NS)))
    assert l1(Av)<=9*l1(A)
    assert all(transport(Av,[G]*NS)==Av for G in SO)

# Negative control for moving the supremum through a coefficient sum.
# Each of the 81 distinct color outcomes is attainable by choosing
# independent proper signed permutations at the four distinct sites.
A=mono(*(var(site,0,site) for site in range(NS)))
choices=[next(G for G in SO if G[row][0]==1) for row in range(3)]
sup={}
for Gs in product(choices,repeat=4):
    B=transport(A,Gs)
    assert l1(B)==1
    for k,v in B.items(): sup[k]=max(sup.get(k,F(0)),mag(v))
assert len(sup)==81 and sum(sup.values())==81>9*l1(A)

# Finite selection/rooted enlargement with rational grade damping r^c.
# Toy one-dimensional labels deliberately use a smaller ball than the
# actual four-dimensional cardinal bound; path cost is a generic factor.
Nroot=0
for _ in range(96):
    B=rng.randint(1,5); x=rng.randint(-2,2)
    k=rng.randint(0,3); power=rng.randint(0,2)
    labels=[(rng.randint(-24,24),rng.randint(1,6),abs(rr())) for _ in range(64)]
    # old per-anchor Hit C for the already stronger-exponent price p_i
    old={r:sum(p for r0,c,p in labels if r0==r) for r,c,p in labels}
    C=max(old.values())
    f=lambda c: F(2,3)**c*c**k*(1+((2*B+1)**4+3)*c)**(k*power)
    N=lambda c: [r for r in old if abs(x-r)<=2*(B+2)*c]
    new=sum(p*f(c) for r,c,p in labels if r in N(c))
    exact_ball=C*sum(len(N(c))*f(c) for c in range(1,7))
    generic=C*sum((4*(B+2)*c+1)**4*f(c) for c in range(1,7))
    assert new<=exact_ball<=generic
    Nroot+=1

print(f"{Ntransport} rational SO3 substitution / flat subtraction / spin-B symmetrization checks")
print("64 antisymmetric exterior collision checks, 8 invariant-reference gauge transport checks, 6 exact finite Reynolds checks")
print("81-coefficient supremum versus pointwise norm negative control passed")
print(f"{Nroot} finite rooted grade/ball-price checks")

# Native cover connectivity uses max-distance <=1, not axis-link adjacency.
# Verify the added one-ball bridge construction on literal 4D periodic cubes.
from collections import deque
from itertools import product as cartprod
def dist(a,b,n):
    return max(min((x-y)%n,(y-x)%n) for x,y in zip(a,b))
def ball(o,B,n):
    return {tuple((x+t)%n for x,t in zip(o,delta))
            for delta in cartprod(range(-B,B+1),repeat=4)}
def axis_neighbors(x,n):
    for j in range(4):
        for s in (-1,1):
            y=list(x);y[j]=(y[j]+s)%n;yield tuple(y)
def connected_axis(H,n):
    root=next(iter(H));seen={root};q=deque([root])
    while q:
        for y in axis_neighbors(q.popleft(),n):
            if y in H and y not in seen: seen.add(y);q.append(y)
    return seen==H
Nbridge=0
for B in (1,2):
    n=31
    for ndim in (2,3,4):
        for start in (0,n-2):
            o=(start,)*4
            v=tuple((x+(2*B+1 if j<ndim else 0))%n
                    for j,x in enumerate(o))
            C0,C1=ball(o,B,n),ball(v,B,n)
            H=C0|C1
            assert not connected_axis(H,n) # diagonal touching, no axis edge
            u=tuple((x+(B if j<ndim else 0))%n for j,x in enumerate(o))
            w=tuple((x+(B+1 if j<ndim else 0))%n for j,x in enumerate(o))
            assert u in C0 and w in C1 and dist(u,w,n)==1
            path=[u];cur=list(u)
            for j in range(ndim):
                cur[j]=(cur[j]+1)%n;path.append(tuple(cur))
            assert path[-1]==w and len(path)-1<=4
            H.update(path)
            assert connected_axis(H,n)
            assert H <= C0|C1|ball(u,B,n) # 3 balls <= 2c
            assert len(H)<=2*((2*B+1)**4+3)
            assert max(dist(o,x,n) for x in H)<=4*(B+2)
            Nbridge+=1
# A finite locality obstruction: a zero extension by a GLOBAL good test
# changes a local value when only the remote coordinate changes.
G={(a,0) for a in (0,1)}
global_mask=lambda a,b: int((a,b) in G)
assert global_mask(0,0)!=global_mask(0,1)
projection={a for a,b in G}
local_extension=lambda a,b: int(a in projection)
assert local_extension(0,0)==local_extension(0,1)
print(f"{Nbridge} periodic diagonal-bridge geometry controls; global-mask locality negative control")
