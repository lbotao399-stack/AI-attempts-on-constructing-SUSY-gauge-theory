"""Exact D06 R127 compressed square, strand and sheet suppliers; no floating arithmetic."""
from fractions import Fraction as F
from math import factorial
from collections import Counter,defaultdict
from itertools import product
from functools import lru_cache
from pathlib import Path
from hashlib import sha1
wd=Path(__file__).resolve().parent
for r,n,h0 in [(123,'path123.md','b56e24193e3bbef297c0a73a3e98905a9ca1f3e8'),(125,'mask125.md','5b0e94067ce5c1bd647d52a60b982f9344b58cbb'),(126,'dense126.md','730d5346b8f1f2f159bac1d3f6ddafef6a1b0d49'),(126,'clock126.md','aad9083e3743290b66cdbf5f28c00be2fcf77dfd')]:
    p=next(z for z in [wd/n,wd.parent/f'r{r}_research'/n] if z.exists())
    d=p.read_bytes();assert sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()==h0
K=104;ds=(4,8,12,16)
@lru_cache(None)
def neighbors(p):
    # evolve orbit MASS (not the count at a single representative!)
    N=Counter()
    for i in range(3):
        for v in (-1,1):
            q=list(p);q[i]=abs(q[i]+v);N[tuple(sorted(q,reverse=True))]+=1
    return tuple(N.items())
W={k:[] for k in ('sq','li','pl',*ds)};L={(0,0,0):1}
for n in range(K+1):
    assert sum(L.values())==6**n
    a=L.get((0,0,0),0);b=L.get((1,0,0),0);d=L.get((1,1,0),0)
    assert b%6==0 and d%12==0
    W['sq'].append(a+b//3+d//12)
    axis=sum(m*(3 if p[0]==0 else int(p[1]==0)) for p,m in L.items())
    plane=sum(m*p.count(0) for p,m in L.items())
    assert axis%3==0 and plane%3==0
    W['li'].append(axis//3);W['pl'].append(plane//3)
    # Independent one-dimensional marginal = stay in one plane at n:
    assert W['pl'][n]==sum(factorial(n)//(factorial(i)**2*factorial(n-2*i))*4**(n-2*i) for i in range(n//2+1))
    for D in ds:W[D].append(sum(m for p,m in L.items() if sum(p)>=D))
    if n<K:
        M=defaultdict(int)
        for p,m in L.items():
            for q,count in neighbors(p):M[q]+=count*m
        L=M
def C(x):return (x+1/x)/2
h=F('0.12500001');b=F('1.001')
table=[('1',4,'5.64','5.60','3.05'),('1',8,'7','6.94','3.41'),
       ('1',16,'7.12','7.05','3.43'),('1.10',12,'6.45','6.39','3.11'),
       ('1.20',12,'5.89','5.83','2.84'),('1.35',12,'5.18','5.12','2.50'),
       ('1.50',16,'4.60','4.54','2.22'),('1.75',16,'3.80','3.72','1.83'),
       ('2',16,'2.94','2.84','1.47')]
def check(k,x,u,degree,R):
    # k upper-bounds the scalar base hop; h bounds true kappa (individually).
    l=h*degree*(C(x*u)-C(x))*R
    assert (1-l)*(1-6*k)>F(1,20000)
    assert 6*h*x*u*F(2,10**6)<F(1,50000)
    assert 6*h*x*u*F('1.000002')<50
for v,D,*u in table:
    x=b*F(v);k=h*C(x);raw=(6*k)**105/(1-6*k)
    for name,j,degree in zip(('sq','li','pl'),u,(2,2,4)):
        RR=sum((s+t)*k**i for i,(s,t) in enumerate(zip(W[name],W[D])))+raw
        check(k,x,F(j),degree,RR)
# Parallel planes ordered on the twice-infinite periodization, allowing cumulative
# two forward/backward geometric returns, incl cyclic winding. Exact root enclosures.
k=h*C(b);a=1-4*k;lo=F('.433');hi=F('.268')
assert a>0 and a*a-4*k*k>lo**2 and 2*k/(a+lo)<hi
for D,u in [(1,'2.61'),(2,'3.18'),(3,'3.36'),(4,'3.41'),(8,'3.43')]:
    R=(1+hi**D)/(1-hi**D)/lo;check(k,b,F(u),4,R)
# Independent finite periodic recurrence, all actual nonsorted (irregular incl torus seam)
# layer calendars at N=10. q chosen so a=k(q+q^-1) exactly, a=1-4k.
q=F(4,15);k0=1/(4+q+1/q);a0=1-4*k0;g=1/(a0-2*k0*q)
N=10
arc=lambda t:g*(q**(t%N)+q**(N-t%N))/(1-q**N)
for t in range(N):assert a0*arc(t)-k0*(arc(t-1)+arc(t+1))==int(t==0)
ncal=0
for mask in range(1,2**N):
    z=[t for t in range(N) if mask>>t&1];D=min([(z[(i+1)%len(z)]-z[i])%N or N for i in range(len(z))])
    for v in z:assert sum(arc(t-v) for t in z)<=g*(1+q**D)/(1-q**D)
    ncal+=1
# Genuine adjoint star: imaginary Cartan left tilt e^Y R (e^Y Hermitian with inverse
# e^-Y), independent real signed 3D color rotations, real AP sign and backwards
# algebraic inverse. Use rational complex vectors (rational length exactly one).
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
def times(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x):return(x[0],-x[1])
def sc(s,x):return(x[0]*s,x[1]*s)
def rot(x,R):return tuple(sc(1 if s>0 else -1,x[abs(s)-1]) for s in R)
def inv(R):return tuple(next((1 if s>0 else -1)*(i+1) for i,s in enumerate(R) if abs(s)==j) for j in (1,2,3))
def boost(x,i,w):
    i1=(i+1)%3;i2=(i+2)%3;c=C(w);s=(w-1/w)/2;y=list(x)
    y[i1]=plus(sc(c,x[i1]),times((0,-s),x[i2]));y[i2]=plus(sc(c,x[i2]),times((0,s),x[i1]));return tuple(y)
def inner(x,y):return sum(times(conj(a),b)[0] for a,b in zip(x,y))
rs=((1,-3,2),(3,2,-1),(-2,1,3),(-1,-2,3))
p=((F(2,3),0),(0,F(1,3)),(F(2,3),0));assert inner(p,p)==1
assert rot(rot(p,rs[0]),rs[1])!=rot(rot(p,rs[1]),rs[0])
M=5; sights=list(product(range(M),repeat=3))
vi=lambda x:rot(p,rs[(x[0]+2*x[1]+3*x[2])%4])
# Full and two independently pruned representatives of the actual spatial AP B;
# intermediate corner needn't have constant degree.
cases=0
for mode in (0,1,2):
    form=F(0); bound=F(0)
    for x in sights:
        for i in range(3):
            y=tuple((t+(j==i))%M for j,t in enumerate(x)); seam=-1 if x[i]==M-1 else 1
            e=i+sum((j+2)*t for j,t in enumerate(x))
            retained=(mode==0 or e%(4+mode)!=0)
            w=F('7.12712') if i!=2 and x[2]==0 else F('1.001')
            R=rs[(e+2*i)%4];u=vi(x);v=vi(y);ax=(e+i)%3;rv=rot(v,R)
            forward=boost(rv,ax,w);reverse=rot(boost(u,ax,1/w),inv(R))
            spin=inner(u,forward)+inner(v,reverse)
            c=C(w); herm=tuple(sc(1 if n==ax else c,z) for n,z in enumerate(rv))
            assert spin==2*inner(u,herm)
            assert seam*spin<=2*c
            assert rot(boost(forward,ax,1/w),inv(R))==v
            form+=retained*seam*spin;bound+=2*c;cases+=1
    assert form<=bound
# Fixed grade summability and unfiltered finite ratios.
q=F(1000,1001);j=200000
assert 2*q**1000<1 and q*F(2*j+3,2*j+1)**2<F(1999,2000)
assert 16*50*10**5*(1+4*10**6)**3*2000*(2*j+1)**2<2**199
# All sample thresholds ensure W cubed after the two-clock odd small coefficient.
def loglb(z):
    a=(z-1)/(z+1);return 2*sum(a**(2*i+1)/(2*i+1) for i in range(48))
for a,u in [('.128','7.12'),('.129','7.05'),('.203','3.43'),('.217','3.18')]:
    assert F(a)*loglb(F(u))>F(1,4)
print(f'PASS 4 source pins; 105 cubic-orbit walk orders and independent plane return counts, 27 mixed compression margins + 5 parallel-plane margins, {ncal} irregular cyclic calendars, {cases} noncommuting adjoint AP hop/deletion checks; W and fixed-floor chain budgets.')
