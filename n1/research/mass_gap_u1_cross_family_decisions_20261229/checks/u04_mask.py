# (1) toy hard-mask limit; (2) SU(2) clip; (3) exact exponents. Pure python.
import math, random, sys, time
from fractions import Fraction as F
R=random.Random(1); t0=time.time()
# 4 modes, P+ = {0,1}, P-={2,3}; Pi(th)= quaternionic line rotated by th (index 0), or full/other (index -+2)
def cr(v,i):
    b=1<<i; return {s|b:(-x if bin(s&(b-1)).count('1')&1 else x) for s,x in v.items() if not s&b}
def an(v,i):
    b=1<<i; return {s^b:(-x if bin(s&(b-1)).count('1')&1 else x) for s,x in v.items() if s&b}
def X(v,j): return (cr(v,1) if j==0 else {s:-x for s,x in cr(v,0).items()}) if j<2 else an(v,j)
def psi(th,idx):
    c,s=math.cos(th),math.sin(th); u=[c,0,s,0]; w=[0,c,0,s]   # line; vacuum coefficient cos^2 vanishes at pi/2
    vs=[u,w] if idx==0 else [u,w,[-s,0,c,0],[0,-s,0,c]]       # idx 2: full rank 4
    st={0:1.0}
    for v in reversed(vs):
        o={}
        for i in range(4):
            if v[i]:
                for a,x in cr(st,i).items(): o[a]=o.get(a,0)+v[i]*x
        st=o
    return st
def mel(W,th,idx):
    v=psi(th,idx)
    for j in reversed(W): v=X(v,j)
    return v.get(3,0.0)
a,b=0.4,2.0   # hard mask arc contains the zero of the vacuum coefficient at pi/2
def mu(th,e): # smooth 0..1 -> indicator of [a,b] in L1
    S=lambda x:0. if x<=0 else 1. if x>=1 else x*x*(3-2*x)
    return S((th-a)/e+.5)*S((b-th)/e+.5)
def dmu(th,e):
    S=lambda x:0. if x<=0 else 1. if x>=1 else x*x*(3-2*x); dS=lambda x:0. if x<=0 or x>=1 else 6*x*(1-x)
    return (dS((th-a)/e+.5)*S((b-th)/e+.5)-S((th-a)/e+.5)*dS((b-th)/e+.5))/e
dens=lambda th:1+.3*math.cos(th)+.2*math.sin(2*th)
print("mask term int mu_j' * density * <Om+,W Psi>  (what the smooth identity adds)")
N=20000
for nm,W,idx in (("charge -2 word, index 0",(2,3),0),("charge  0 word, index 0",(0,2),0),("charge  0 word (0,3)",(0,3),0),("charge -2 word, index 2",(2,3),2)):
    out=[]
    for e in (.2,.05,.0125):
        h=2*math.pi/N; tot=0
        for k in range(N):
            th=(k+.5)*h; d=dmu(th,e)
            if d: tot+=d*dens(th)*mel(W,th,idx)*h
        out.append(tot)
    lim=dens(a)*mel(W,a,idx)-dens(b)*mel(W,b,idx)
    print(f"  {nm:26s} widths .2,.05,.0125: "+" ".join(f"{x:+.6f}" for x in out)+f"  sharp boundary value {lim:+.6f}")
h=2*math.pi/N
for e in (.2,.05,.0125):
    l1=sum(abs(mu((k+.5)*h,e)-(a<(k+.5)*h<b)) for k in range(N))*h; mx=max(abs(dmu((k+.5)*h,e)) for k in range(N))
    print(f"  width {e}: ||mu-chi||_1={l1:.4f}  sup|mu'|={mx:.1f}")
# (2) clip
def q():
    v=[R.gauss(0,1) for _ in range(4)]; n=math.sqrt(sum(x*x for x in v)); return [x/n for x in v]
def mul(p,r): return [p[0]*r[0]-p[1]*r[1]-p[2]*r[2]-p[3]*r[3],p[0]*r[1]+p[1]*r[0]+p[2]*r[3]-p[3]*r[2],p[0]*r[2]-p[1]*r[3]+p[2]*r[0]+p[3]*r[1],p[0]*r[3]+p[1]*r[2]-p[2]*r[1]+p[3]*r[0]]
inv=lambda p:[p[0],-p[1],-p[2],-p[3]]
dist=lambda p,r:math.sqrt(sum((x-y)**2 for x,y in zip(p,r)))  # operator-norm chord on SU(2)
def near(ch,ax=None): # element at chord exactly ch from 1
    c=1-ch*ch/2; s=math.sqrt(max(0,1-c*c)); ax=ax or q()[1:]; n=math.sqrt(sum(x*x for x in ax)); return [c]+[s*x/n for x in ax]
one=[1.,0,0,0]; w1=w2=0
for T in range(40000):
    d0=10**R.uniform(-4,-1.5); eta=10**R.uniform(-3,-1); ax=[1,.0,.0] if T%2 else None
    U=[q() for _ in range(3)]; p=near(eta*R.random() if T%4 else eta,ax)
    U.append(mul(inv(p),mul(mul(U[0],U[1]),inv(U[2]))))   # U0U1U2^-1U3^-1 = p
    if ax: U=[one,one,one,inv(near(eta,ax))]
    V=[mul(near(2*d0,ax if ax is None or i<2 else [-1,0,0]),u) for i,u in enumerate(U)]
    pl=mul(mul(mul(V[0],V[1]),inv(V[2])),inv(V[3])); w1=max(w1,dist(pl,one)/(eta+8*d0))
    L=R.choice((3,5,9)); x=y=one
    for i in range(L):
        u=q() if ax is None else one; x=mul(x,u); y=mul(y,mul(near(2*d0,ax),u))
    w2=max(w2,dist(x,y)/(2*L*d0))
print(f"clip: max plaquette/(eta+8d0)={w1:.6f}  max straight path/(2 L d0)={w2:.6f}  (must be <=1)")
# (3) exponents, linear forms in (1,eps,eps1) for M0s, MsN
v=lambda *c:tuple(map(F,c)); ad=lambda *z:tuple(map(sum,zip(*z))); neg=lambda z:tuple(-x for x in z)
y=ad(v(-1,2,0),neg(v(1,0,-2)))
print("  |y| exponent",[str(x) for x in y])
Z=v('1/2',1,0); pull=v('1/2',1,0)
rel0=ad(Z,y); rels=ad(Z,pull,y); un0=Z; uns=ad(Z,v('-3/2',1,0))
print("  relevant: M0s",[str(x) for x in rel0]," MsN",[str(x) for x in rels]); print("  unread:   M0s",[str(x) for x in un0]," MsN",[str(x) for x in uns])
ev=lambda z:z[0]+z[1]*F(1,100)+z[2]*F(1,100)
print("  at eps=eps1=1/100: relevant MsN",ev(rels),"unread MsN",ev(uns),"both < -1/20:",ev(rels)<F(-1,20) and ev(uns)<F(-1,20)," relevant M0s",ev(rel0))
print("  a_N^(1/20) with a_N=a0 exp(-(3pi^2/11)(x_N-x)): rate 3pi^2/",F(11)*20)
# rare price: smallest log x with c' S^2 - losses > 4 S^{3/2}, S=exp((loglogx)^2), 1/c'=(1+loglogx)^.1, losses K(1+ll)^3(1+logx)
for K in (10,1000):
    ll=1.0
    while True:
        S=math.exp(ll*ll);
        if S*S/(1+ll)**.1-K*(1+ll)**3*(1+math.exp(ll))>4*S**1.5: break
        ll+=.01
    print(f"  rare price wins for loss const {K} from loglog x={ll:.2f} (log x={math.exp(ll):.1f}); S^2/x there = {math.exp(2*ll*ll-math.exp(ll)):.2e}")
for ll in (3,4,5,6): print(f"  loglog x={ll}: S^2/x_N = exp({2*ll*ll-math.exp(ll):.1f})")
print("time",round(time.time()-t0,1))
