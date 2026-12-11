"""Independent exact finite-field probes: chiral covariance, delta probes, half-cell Ward, soft zeros and band normalizations. Not dynamics."""
from itertools import permutations, product
from functools import lru_cache
from collections import defaultdict
from fractions import Fraction
import hashlib,sys
from pathlib import Path
d=Path(sys.argv[1])
pins={'axial_marked_torque151.md':'a06fb27785fb63666c5590652f2e9242ba9b5357','pressure_moment_dictionary151.md':'a67f28be5e27527231a960e25045ab0da32dbaed','marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d'}
for n,o in pins.items():
    b=(d/n).read_bytes(); assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==o
N,L=12,97
inv=lambda t:pow(t%L,-1,L)
z=next(t for t in range(2,L) if pow(t,12,L)==L-1 and pow(t,8,L)!=1)  # primitive order 24
I=pow(z,6,L)
e=lambda s:pow(z,s%24,L)
def S(s): return (e(s)-e(-s))*inv(2*I)%L
def K(s): return (e(s)+e(-s))*inv(2)%L
a,Q=inv(3),7   # formal physical length and wavevector prefactor; phases use exact roots
g=lambda t: S(2*t)*inv(a*Q)%L
eta=lambda t:S(2*t+1)*inv(K(1)*a*Q)%L
for h in range(N):
    assert (eta(h)+eta(h-1)-2*g(h))%L==0
    assert ((eta(h+1)-eta(h-1))*inv(2)-g(h+1)+g(h))%L==0
signs=list(product([-1,1],repeat=4))
def sgn(p):return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
def orbit(k):
    return {tuple(s[t]*k[p[t]] for t in range(4)) for p in permutations(range(4)) for s in signs if sgn(p)*s[0]*s[1]*s[2]*s[3]==1}
bands=[orbit(k) for k in [(0,0,0,0),(1,0,0,0),(1,2,0,0),(1,2,3,4)]]
def idx(k,h):return sum(t*x for t,x in zip(k,h))
@lru_cache(None)
def ds(k):
    return sum(c*(e(2*k*n)-e(-2*k*n)) for n,c in [(1,3*inv(4)),(2,-3*inv(20)),(3,inv(60))])%L
@lru_cache(None)
def C(h,b):
    return sum(e(2*idx(k,h)) for k in bands[b])*inv(N**4)%L
@lru_cache(None)
def DC(h,i,b):
    def f(n):return C(tuple(x+(n if t==i else 0) for t,x in enumerate(h)),b)
    return ((f(1)-f(-1))*3*inv(4)-(f(2)-f(-2))*3*inv(20)+(f(3)-f(-3))*inv(60))%L
assert C((1,2,3,4),3)!=C((-1,2,3,4),3),'must detect improper reflection'
cnt=sft=bandcnt=nonz=0
for i,j in permutations(range(4),2):
    k,l=(t for t in range(4) if t not in [i,j])
    def W(h):
        y=list(h);y[i],y[j],y[k]=h[j],h[i],-h[k];return tuple(y)
    def T(h):
        y=list(h);y[k],y[l]=-h[l],h[k];return tuple(y)
    E=[s for s in signs if s[0]*s[1]*s[2]*s[3]==1]
    for seed in [(1,2,3,4),(2,1,0,-3),(4,0,2,1)]:
        # Construct averaged orbit sources by PUSHFORWARD of one bare delta function.
        v=defaultdict(int)
        h=seed
        for _ in range(4):
            v[h]+=inv(4);h=T(h)
        bdiff=defaultdict(int)
        for h,t in v.items():bdiff[W(h)]+=t;bdiff[h]-=t
        w=defaultdict(int)
        for h,vv in bdiff.items():
            u=vv*(a*Q*h[j]*inv(S(2*h[j])) if h[j] else 1)%L
            for s in E:w[tuple(x*y for x,y in zip(h,s))]+=u*s[i]*s[j]*inv(8)
        w={h:v%L for h,v in w.items() if v%L}
        for f in (0,-1,1):
            for t in [-1,*range(4)]:
                assert sum(v*e(-2*f*h[j])*(1 if t<0 else a*h[t]) for h,v in w.items())%L==0
                sft+=1
        for t in range(4):
            for u in range(t,4):
                if {t,u}!={i,j}:assert sum(v*h[t]*h[u] for h,v in w.items())%L==0
        def form(p):return a**4*sum(v*e(-2*idx(p,h)) for h,v in w.items())%L
        def pm(p,f):return tuple(-v+(f if t==j else 0) for t,v in enumerate(p))
        for b,bb in enumerate(bands):
            original=(seed[i]*DC(seed,j,b)-seed[j]*DC(seed,i,b))%L
            folded=sum(v*g(h[j])*DC(h,i,b) for h,v in w.items())%L
            assert original==folded
            # Physical price a^-2; inverse Fourier convention N^-4; F normalized by a^4.
            calc=inv(a**2*(a*N)**4*2*I*a*Q)*sum(ds(p[i])*(form(pm(p,-1))-form(pm(p,1))) for p in bb)%L
            assert calc==folded*inv(a*a)%L
            if b==3: nonz+=bool(original)
            bandcnt+=1
        cnt+=1
assert nonz>0
# Continuous shell powers checked separately: K^3 from differentiated quartic, K from D6, K^4 count;
# with K=a^(1/4) beta^(-1/24-delta), a and beta zero at threshold.
assert -2+8*Fraction(1,4)==0 and Fraction(1,3)-8*Fraction(1,24)==0
print(f'PASS: 3 immutable source pins; N={N} 24th-root half-cell phases; 12 ordered shears × 3 delta profiles={cnt}; {sft} soft tests; {bandcnt} direct/inverse weighted band matches; {nonz} nonzero chiral-star controls.')
