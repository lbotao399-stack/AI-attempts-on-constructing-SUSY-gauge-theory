"""Finite exact controls only; not a stochastic, physical-limit or Lean substitute.
Q8 on the unit quaternions integrates constants, first and quadratic coordinates
exactly as Haar(S^3). Its higher moments are NOT used as Haar moments.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

counts = Counter()
def ok(label, prop):
    if not prop:
        raise AssertionError(label)
    counts[label] += 1

# ±1,±i,±j,±k encoded by ±1..±4.
basis = (1,2,3,4)
group = basis + tuple(-i for i in basis)
tab = ((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
def mul(a,b):
    return (1 if a*b>0 else -1)*tab[abs(a)-1][abs(b)-1]
def conj(a):
    return a if abs(a)==1 else -a
def scalar(a):
    return a if abs(a)==1 else 0
def component(x,a):
    return (1 if x>0 else -1) if abs(x)==a else 0
for a,b in product(basis,repeat=2):
    ok("quaternion second moments", Q(sum(component(x,a)*component(x,b) for x in group),8)
       == Q(int(a==b),4))
for H in group:
    raw = Counter()
    for x,y,z in product(group,repeat=3):
        xyz = mul(mul(x,y),z)
        for g in group:
            u4 = mul(conj(xyz), mul(mul(g,H),conj(g)))
            sign = (1 if x*y*z*u4>0 else -1)
            raw[(abs(x),abs(y),abs(z),abs(u4))]+=sign
    gram = Q(0)
    for a,b,c,d in product(basis,repeat=4):
        n = raw[(a,b,c,d)]
        val = Q(n,8**4)
        ok("cycle tensor components", val==Q(scalar(H)*scalar(mul(mul(mul(a,b),c),d)),64))
        gram+=val*val   # independent standard-Gaussian external coordinate covariance
    ok("cycle Gram per holonomy",gram==Q(scalar(H)**2,64))

# One mixed linear and one centered quadratic neighbour integrate to zero
# at the shared vertex (one tested degree-2 case, not all spherical harmonics).
for h,a,b,c in product(group,basis,basis,basis):
    s = sum(component(x,a)*(component(mul(x,h),b)*component(mul(x,h),c)
                            -Q(int(b==c),4)) for x in group)
    ok("adjacent mixed angular modes",s==0)

# All edge subsets on a 3-by-3 patch; isolate nonempty leafless sets; check
# that 5-edge configurations cannot contribute on this particular patch.
edges = [(3*i+j,3*i+j+1) for i in range(3) for j in range(2)]
edges +=[(3*i+j,3*(i+1)+j) for i in range(2) for j in range(3)]
leafless = []
for mask in range(1,1<<len(edges)):
    es = [edge for i,edge in enumerate(edges) if mask>>i & 1]
    deg = Counter(x for edge in es for x in edge)
    active = set(deg)
    if 1 not in deg.values():
        leafless.append(mask)
        ok("leafless lower support",len(es)==4 or len(es)>=6)
        if len(es)==4:
            ok("four is elementary",len(active)==4 and
               max(x//3 for x in active)-min(x//3 for x in active)==1 and
               max(x%3 for x in active)-min(x%3 for x in active)==1)
    else:
        leaf = next(x for x in active if deg[x]==1)
        before=1; after=1
        for u,v in es:
            val = 1 if (u*3+v+mask)%2 else -1
            before *= val
            after *= -val if leaf in (u,v) else val
        ok("single site sign cancellation",before+after==0)
for a,b,c in product(leafless,repeat=3):
    once = (a|b|c) & ~((a&b)|(a&c)|(b&c))
    if once: continue
    k=(a|b|c).bit_count()
    n=a.bit_count()+b.bit_count()+c.bit_count()
    ok("unsigned cubic union exponents",n>=max(2*k,12))

# Exactly normalized four-edge cyclic binary-gauge observation. Check the
# nontrivial denominator, the exact low-noise carrier and correction order.
for p0 in range(1,8):
    p=Q(p0,8); mu=2*p-1; var=1-mu**2
    for j in range(1,8):
        s=Q(j,8)
        ans=Q(0)
        for signs in product((-1,1),repeat=4):
            w=signs[0]*signs[1]*signs[2]*signs[3]
            L=Q(0); N=Q(0)
            for H,ph in ((1,p),(-1,1-p)):
                for x,y,z in product((-1,1),repeat=3):
                    us=(x,y,z,x*y*z*H)
                    K=Q(1)
                    for n,u in zip(signs,us): K*=1+s*n*u
                    L+=ph*K/8; N+=ph*(H-mu)*K/8
            D=L-1
            ok("binary orbit and weighted reciprocal",
               (L,N)==(1+s**4*w*mu,s**4*w*var) and 1/L==1-D+D**2/L)
            ans+=N*N/L/16
        ok("exact binary source information",ans==s**8*var**2/(1-s**8*mu**2))

# Discrete sparse collar checks on periodically balanced (including nondivisor)
# partitions: per-axis boundary strips, support separation and exact 4D volume.
for N in range(32,73):
    for nblocks in (2,3,4):
        d = [(j*N)//nblocks for j in range(nblocks)]
        for g in (1,2,3):
            if min((d+ [N])[j+1]-d[j] for j in range(nblocks))<=2*g+1: continue
            def dist(x,y): return min((x-y)%N,(y-x)%N)
            separator={x for x in range(N) if min(dist(x,z) for z in d)<=g}
            collar4=N**4-(N-len(separator))**4
            ok("four-axis collar count",4*collar4<=16*N**3*nblocks*(2*g+1))
            ids = {x:max(i for i,b in enumerate(d) if b<=x)
                   for x in range(N) if x not in separator}
            for x in range(N):
                touched={ids[(x+j)%N] for j in range(-g,g+1) if (x+j)%N in ids}
                ok("periodic reader separation",len(touched)<=1)
for i in range(2,17):
    a=Q(1,i**4); ell=i; M=Q(i+1,3); e=Q(1,i)
    eta=a*e
    ok("physical scale algebra",M*eta**2/a**2==M*e**2 and
       M*(a*ell)**4/a**2==M*a**2*ell**4)
# Higher-moment union occurrence counts using all possible integer totals,
# not claiming each triple is a realizable lattice edge family.
for p,k,c in product(range(2,9),range(4,73),range(1,19)):
    if k<4*c: continue
    for sj,tj in ((1,2),(3,7),(11,23)):
        S=Q(sj); t=Q(1,tj); z=S*t**4
        if c<=p:
            ok("small component envelope",S**c*t**(4*p)<=z**p)
        if c>p:
            ok("long component envelope",S**c*t**k<=z**c)

# Construct actual 2p-replica leafless families in the same 3x3 patch.
# Duplicated replicas ensure every union edge is used at least twice;
# separate families can overlap in arbitrary ways.
import random
rng=random.Random(86)
for p in range(2,9):
    for trial in range(1000):
        if trial%2==0:
            pick=rng.choices(leafless,k=p)*2
        else:
            pick=rng.choices(leafless,k=2*p)
        rng.shuffle(pick)
        degs=[sum((a>>i)&1 for a in pick) for i in range(len(edges))]
        if 1 in degs: continue
        n=sum(a.bit_count() for a in pick); k=sum(bool(x) for x in degs)
        ok("higher replica union powers",n>=max(2*k,8*p))

# Rational orthonormal Walsh characters form a genuine finite probability
# space with inner product E[x*y]; partial weighted Bessel bounds (8).
for d in (2,4,8,16):
    v=[[(-1)**((i&j).bit_count()) for j in range(d)] for i in range(d)]
    def ip(x,y): return sum(Q(a*b,d) for a,b in zip(x,y))
    for i,j in product(range(d),repeat=2):
        ok("finite Walsh orthonormality",ip(v[i],v[j])==int(i==j))
    for offset,power,start in product(range(-2,3),range(1,4),range(d)):
        f=[(j+offset)**power for j in range(d)]
        M=Q(11,5)
        chosen=list(range(start,d,2))
        cov=[Q(i+1,d)*M for i in chosen]
        trace=sum(w*ip(v[i],f)**2 for i,w in zip(chosen,cov))
        ok("weighted Bessel Fourier trace",trace<=M*ip(f,f))

# Direct 4D unit-normalized test DFT on finite torus: its maximum
# <= (sum abs values)/(N^4); use a delta and parity modes (real rational).
for N in (4,6,8,10):
    test={(i,j,k,l): Q((-1)**(i+j+k+l)*(i+2*j+3*k+4*l),3)
          for i,j,k,l in product(range(2),repeat=4)}
    for mode in product(range(2),repeat=4):
        b=sum(q*(-1)**sum(x*m for x,m in zip(h,mode)) for h,q in test.items())/N**4
        ok("unit-normalized Fourier test sup",abs(b)<=sum(abs(q) for q in test.values())/N**4)
for n in range(1,8):
    a=Q(1,36*3**n); P=Q(3**n)
    z=Q(2,7)
    ok("joint good physical price",z/(P**4*a**2)==36**4*a**2*z)
for b,q,p in product(range(2,8),range(1,6),range(3,19)):
    if p<=2*q: continue
    z=Q(1,b); a=z**q
    ok("joint high-moment bad price",z**p/a**2==z**(p-2*q))

print("exact finite controls:",sum(counts.values()))
for name,n in counts.items(): print(f"  {name}: {n}")
