# Remaining explicit R low reads: x1 certificate and x3 force-coordinate reader
Signed OpenAI Dot GPT-6 Dot literal integral lane, Dec27. Companion x2 certified angular coefficient and exact BZ formula notes. No full E07 or overlap cubic result. All units as in those notes; v1=v2=0 for root profile. Write x1_open,x2_open for literal positive open term before the minus in R; r_* denotes the entire bracket in R including half trace and minus open, before g²/2.

## Certified x1
Exact same symbolic Clifford derivatives and even-sine projection as x2, followed by symmetric permutation average and relation w²=13−6S1+2S2, yield
 x1_open integrand = −[6 S1 w²+120 S1 w+60 S1−60 S3 w−30 S3+48 S4 w+24 S4+w⁴+24w³−w²−312w−156]/[12 w³(w+1)²],
where S_i elementary symmetric polynomials in c_j=cos r_j. Exact symbolic identity replay PASS.
On strip |Im r|≤.1 use |c|<1.006, |w|<7.03, Rew>.76 proved in x2 certificate. Bound |S1|≤4*1.006, |S3|≤4*1.006³, |S4|≤1.006⁴ and triangle inequality; resulting rational bound on |integrand| is <1240, use 2048. Positive exp Taylor 60 terms gives e^19.2>200000000, so N192 trapezoid remainder ≤2048[(1+2/199999999)^4−1]=131072000000000003276800000000/1599999968000000239999999200000001 =.0000819200016384. Exact dyadic node sum N192 lower −14809034096575764995477/6120186961799060196950016, upper −236944545545210197082351/97922991388784963151200256, ≈−.00241970289290354. Thus −.002501622895 < x1_open < −.002337782891. The R trace term does not contribute to x1, so r_* x1=−x1_open.

## Exact x3 read including trace, and independent literal check
Use B_2(y)=½ y_1², constant spin. This is a valid curl jet (gauge equivalent to radial quadratic), F12=y1. The original clover is exact on this polynomial and central derivative exact at root. In basis (7), O1→−γ2, O2→γ2, O3→γ2, so r_test=−x1_R+x2_R+x3_R. To obtain r_test, evaluate the open term BZ at soft gauge μ=2, momentum k along 1, spin p=0, and apply −½∂²_k; denote o_test. For the global trace derivative color tr(ad T_a ad T_b)=−C_A δ_ab, both second Fréchet orders survive:
−C_A ∫ tr_spin [F2ord(p,p−k,p;V_μ(p,p−k),L_ν(p−k,p))+F2ord(p,p+k,p;L_ν(p,p+k),V_μ(p+k,p)) + δμν F1(p,p;2cos(kν/2) Γ(iγν sin pν−cos pν))] dp,
with ν=2 for the chosen test (other directions vanish by scalar Hessian symmetry). Incoming Ad frame derivative times trace of one color generator is exactly zero. Apply −½∂²_k to obtain t_test. Then r_test=½t_test−o_test, x3_R=r_test−x1_open+x2_open. This is an exact analytic BZ integral with all signs and no ambiguous inverse; numerical finite-difference quadrature below is only illustrative for x3. The trace BZ formula was independently validated against literal finite matrix H on 2^4 all-axis AP with k=(π,0,0,0), δ=1e−3. Transverse index μ=ν=1 (zero-based) analytic .15754798472669226 vs finite .15754799659317698 (difference1.18665e−8); longitudinal μ=ν=0 analytic≈0 and finite0, mixed (1,0)=0 and (0,1) finite2.3e−9. Literal full trace test retains both local link directions and perturbed frame coefficients.

Numerical quadratic test at N16 δ=.005: o=.00916232102855493, t=−.07109666679700963, r_test=−.04471065442705974. N20 δ=.01: o=.00916256917875824, t=−.07110529273166133, r_test=−.04471521554458890, x3_R≈−.026399340986166. Thus all five starting numerical low reads r_* in the exact E2 R bracket are approximately (v1,v2,x1,x2,x3)=(0,0,+.002419702893,−.015896171666,−.02639934); x1,x2 have stated certified intervals, x3 exact formula but numerical estimate only. The breaking row β limit −2 r_* in the literal five coordinates is approximately (0,0,−.004839405786,+.031792343331,+.05279868), conditional on actual grade2 transport. Force quotient trace correction remains conditional as in x2 note. Do not report x3 estimate as a rigorous quadrature enclosure.

## Runnable exact symbolic and interval checks
```python
import sympy as S
I=S.I;b,w=S.symbols("b w",real=True);ss=S.symbols("s0:4",real=True);cs=S.symbols("c0:4",real=True)
def sign(a,b):return (-1)**sum((a>>i&1)*(b>>j&1) for i in range(4) for j in range(i))
SIG=[[sign(a,b) for b in range(16)] for a in range(16)]
def plus(*xs):
 out={}
 for a in xs:
  for m,c in a.items():out[m]=out.get(m,0)+c
 return out
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():out[i^j]=out.get(i^j,0)+SIG[i][j]*x*y
 return out
def scale(a,c):return {m:x*c for m,x in a.items()}
def prod(*xs):
 o={0:S.Integer(1)}
 for x in xs:o=mul(o,x)
 return o
G={15:S.Integer(1)};gam=[{1<<i:S.Integer(1)} for i in range(4)];H=mul(G,{0:b,**{1<<i:I*ss[i] for i in range(4)}});Sp=scale(G,-1)
ar=1/(2*w*(w+1));aq=ar;ap=1/(w+1)**2
A=ar-aq-ap;B=-ar+aq-ap;C=-ar-aq+ap; D=ar+aq+ap; den=4*w**5*(w+1)**3
def proj(z,mask):
 za=mul({mask:SIG[mask][mask]},z);return za.get(0,0)-za.get(15,0)
def calc(mu,rho,tau):
 E=mul(G,{1<<mu:cs[mu],0:-I*ss[mu]}); wqk=-ss[rho]*(b+cs[rho])/w
 Hk=scale(mul(G,{0:ss[rho],1<<rho:I*cs[rho]}),-1)
 Sp_p=scale(mul(G,gam[tau]),I)
 ar_k=-ar*wqk/(2*w);aq_k=-aq*wqk*(1/(2*w)+1/(w+1));ap_k=-ap*wqk/(w+1)
 Ak=ar_k-aq_k-ap_k; Bk=-ar_k+aq_k-ap_k; Ck=-ar_k-aq_k+ap_k;Dk=ar_k+aq_k+ap_k
 out=0;mask=2 if tau==0 else 7
 for nu in range(4):
  F=mul(G,{1<<nu:1+cs[nu],0:-I*ss[nu]});Fp=scale(G,-I) if nu==tau else {};Fk=mul(G,{1<<nu:ss[nu],0:I*cs[nu]}) if nu==rho else {}
  FF=plus(mul(Fp,Sp),mul(F,Sp_p));FFk=mul(Fk,Sp_p)
  terms=[
   (Ak/w,[H,E,Fp]),(Bk/w,[E,H,Fp]),
   (B/w,[E,Hk,Fp]),(-B*wqk/w**2,[E,H,Fp]),
   (Ck,[E,FF]),(C,[E,FFk]),
   (Dk/w**2,[H,E,H,FF]),(D/w**2,[H,E,Hk,FF]),
   (-D*wqk/w**3,[H,E,H,FF]),(D/w**2,[H,E,H,FFk])]
  for coeff,args in terms:
   c=S.cancel(coeff*den/4)
   assert S.denom(c)==1 or not S.denom(c).has(w)
   zz=proj(prod(gam[nu],G,*args),mask)
   out+=S.expand(c*zz)
 pp=S.Poly(out,*ss);res=0
 for ex,co in pp.terms():
  if not any(i%2 for i in ex):res+=co*S.prod((1-c*c)**(i//2) for c,i in zip(cs,ex))
 return S.expand(res)
import itertools
num=S.expand(-(calc(1,0,2)-calc(0,1,2)))
red=S.cancel(S.rem(num,b*b+4-sum(c*c for c in cs)-w*w,b)/(-2*w*w*(w+1)))
avg=S.expand(sum(red.xreplace(dict(zip(cs,p))) for p in itertools.permutations(cs))/24)
expr,rem,gens=S.symmetrize(avg,list(cs),formal=True);assert rem==0
e1,e2,e3,e4=[v for v,p in gens]
expr=S.expand(expr.subs(b,3-e1).subs(e2,(w*w-13+6*e1)/2))
target=(6*e1*w*w+120*e1*w+60*e1-60*e3*w-30*e3+48*e4*w+24*e4+w**4+24*w**3-w**2-312*w-156)/6
assert S.expand(expr-target)==0
print("Exact x1 symmetric numerator identity PASS.")
```

```python
from fractions import Fraction as F
from math import isqrt
import itertools, math,time
D=1<<60
# Exact Machin π interval by alternating arctan tails
def atan_int(q,n):
 s=sum((F(1,(-1 if j%2 else 1)*(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
 nxt=F(1,(-1 if n%2 else 1)*(2*n+1)*q**(2*n+1))
 return min(s,s+nxt),max(s,s+nxt)
p5=atan_int(5,50);p239=atan_int(239,20);pi=(16*p5[0]-4*p239[1],16*p5[1]-4*p239[0])
def cos_int_point(x,n=32):
 t=F(1);s=t
 for j in range(1,n+1):
  t=-t*x*x/F((2*j-1)*(2*j));s+=t
 nxt=-t*x*x/F((2*n+1)*(2*n+2))
 return min(s,s+nxt),max(s,s+nxt)
def floorF(x):return x.numerator*D//x.denominator
def ceilF(x):return -((-x.numerator*D)//x.denominator)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 m=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return min(m)//D,-(-max(m)//D)
def num(a,n):return (n*a[0],n*a[1]) if n>=0 else (n*a[1],n*a[0])
def div(a,b):
 assert b[0]>0
 # evaluate four directed rational endpoint quotients
 vals=[(x*D,y) for x in a for y in b]
 return min(p//q for p,q in vals),max(-(-p//q) for p,q in vals)
def sqrt(a):
 assert a[0]>=0
 lo=isqrt(a[0]*D);hi=isqrt(a[1]*D)
 return lo,hi if hi*hi==a[1]*D else hi+1
one=(D,D);zero=(0,0)
def nodes(n):
 # n is full periodic even grid
 c=[];x=[]
 for j in range(n//2):
  lo=F(2*j+1,n)*pi[0];hi=F(2*j+1,n)*pi[1]
  co=(floorF(cos_int_point(hi)[0]),ceilF(cos_int_point(lo)[1]))
  c.append(co);x.append(div(sub(one,co),(2*D,2*D)))
 return c,x
def sumint(vals):
 s=zero
 for v in vals:s=add(s,v)
 return s

def calc_x1(N):
 c,x=nodes(N);n=N//2
 cp={(i,j):mul(c[i],c[j]) for i in range(n) for j in range(i,n)}
 xp={(i,j):mul(x[i],x[j]) for i in range(n) for j in range(i,n)}
 tri={(i,j,k):mul(cp[i,j],c[k]) for i in range(n) for j in range(i,n) for k in range(j,n)}
 lo=hi=0;count=0;t=time.time()
 for i,j,k,l in itertools.combinations_with_replacement(range(n),4):
  S1=sumint([c[i],c[j],c[k],c[l]])
  S3=sumint([tri[i,j,k],tri[i,j,l],tri[i,k,l],tri[j,k,l]])
  S4=mul(cp[i,j],cp[k,l])
  P=sumint([xp[i,j],xp[i,k],xp[i,l],xp[j,k],xp[j,l],xp[k,l]])
  w2=add(one,num(P,8));w=sqrt(w2);wp=add(w,one);w3=mul(mul(w,w),w);w4=mul(w2,w2)
  term1=mul(S1,sumint([num(w2,6),num(w,120),num(one,60)]))
  term3=mul(S3,sumint([num(w,-60),num(one,-30)]))
  term4=mul(S4,sumint([num(w,48),num(one,24)]))
  nume=neg(sumint([term1,term3,term4,w4,num(w3,24),neg(w2),num(w,-312),num(one,-156)]))
  v=div(nume,num(mul(w3,mul(wp,wp)),12))
  if i==l:m=1
  elif i==k or j==l:m=4
  elif i==j and k==l:m=6
  elif i==j or j==k or k==l:m=12
  else:m=24
  lo+=m*v[0];hi+=m*v[1];count+=m
 assert count==n**4
 den=D*n**4
 print("N",N,"lo",F(lo,den),"hi",F(hi,den),"dec",lo/den,hi/den,"time",time.time()-t,flush=True)
calc_x1(192)

```

## Literal full trace finite-difference check (numpy, separate script)
```python
import numpy as np, itertools, os
N=2; V=N**4; sites=list(itertools.product(range(N),repeat=4)); ind={x:i for i,x in enumerate(sites)}
I2=np.eye(2); Z2=np.zeros((2,2),complex); sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]],complex); sz=np.diag([1,-1]); gamma=[np.block([[Z2,-1j*s],[1j*s,Z2]]) for s in [sx,sy,sz]]+[np.block([[Z2,I2],[I2,Z2]])]
Gam=gamma[0]@gamma[1]@gamma[2]@gamma[3]; I4=np.eye(4, dtype=complex)
def eps(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if (a-b)*(b-c)*(c-a)>0 else -1
T=[np.array([[eps(a,c,b) for c in range(3)] for b in range(3)],float) for a in range(3)]
def expT(a,t):
 return np.eye(3)+np.sin(t)*T[a]+(1-np.cos(t))*(T[a]@T[a])
def Hmat(U):
 H=np.zeros((12*V,12*V),complex)
 for x in sites:
  ix=ind[x]; sx=slice(12*ix,12*(ix+1));H[sx,sx]+=np.kron(3*Gam,np.eye(3))
  for mu in range(4):
   y=list(x);y[mu]=(y[mu]+1)%N;y=tuple(y);iy=ind[y];sy=slice(12*iy,12*(iy+1));sgn=-1 if x[mu]==N-1 else 1
   A=U[ix,mu]
   H[sx,sy]+=sgn*np.kron(Gam@(gamma[mu]-I4)/2,A)
   H[sy,sx]+=sgn*np.kron(-Gam@(I4+gamma[mu])/2,A.T)
 return H
def Dmat(U):
 H=Hmat(U);ev,vec=np.linalg.eigh(H);assert min(abs(ev))>.2
 return (np.eye(12*V)+np.kron(np.eye(V),np.kron(Gam,np.eye(3)))@((vec*np.sign(ev))@vec.conj().T))/2
p=np.array([np.pi/2,-np.pi/2,np.pi/2,-np.pi/2]); k=np.array([np.pi,0,0,0]); b=0
plane=np.zeros((12*V,4),complex)
for x in sites:
 for j in range(4):plane[12*ind[x]+3*j+b,j]=np.exp(1j*p@x)
def finite(mu,delta):
 # choose B real, normalized plane factor phase c for this mu
 phase=np.exp(.5j*k[mu]);B=np.array([np.exp(1j*k@x).real for x in sites])
 def first(a,nu,alpha):
  U=np.tile(np.eye(3),(V,4,1,1));
  for x in sites:U[ind[x],mu]=expT(b,alpha*B[ind[x]])
  # fixed o=0
  o=(0,0,0,0);z=list(o);z[nu]=N-1;z=tuple(z)
  total=np.zeros((12*V,4),complex)
  # direct outgoing and incoming left derivatives; Ad link inverse coefficient row a
  for x,weights in [(o,np.eye(3)[a]),(z,U[ind[z],nu].T[a])]:
   for d in range(3):
    if abs(weights[d])<1e-15:continue
    Up=U.copy();Um=U.copy(); ix=ind[x]
    Up[ix,nu]=expT(d,delta)@U[ix,nu];Um[ix,nu]=expT(d,-delta)@U[ix,nu]
    total+=weights[d]*(Dmat(Up)-Dmat(Um))@plane/(2*delta)
  return total
 out=np.zeros((4,4),complex)
 for nu in range(4):
  for a in range(3):
   d=(first(a,nu,delta)-first(a,nu,-delta))/(2*delta)
   out+=gamma[nu]@d[np.arange(4)*3+a,:]
 return out
def spec(v):
 b=-1+sum(1-np.cos(v));s=np.sin(v);om=np.sqrt(b*b+s@s)
 H=Gam@(b*I4+1j*sum(gamma[i]*s[i] for i in range(4)));return om,H/om
def Vtx(mu,r,p):
 c=(r[mu]+p[mu])/2;return Gam@(gamma[mu]*np.cos(c)-1j*I4*np.sin(c))
def F1(r,p,E):
 wr,Sr=spec(r);wp,Sp=spec(p);return Gam@(E-Sr@E@Sp)/(2*(wr+wp))
def F2(r,q,p,E,F):
 wr,Sr=spec(r);wq,Sq=spec(q);wp,Sp=spec(p);
 ar=1/((wr+wq)*(wr+wp));aq=1/((wq+wr)*(wq+wp));ap=1/((wp+wr)*(wp+wq))
 EF=E@F;return Gam@((ar-aq-ap)*Sr@EF+(-ar+aq-ap)*E@Sq@F+(-ar-aq+ap)*EF@Sp+(ar+aq+ap)*Sr@E@Sq@F@Sp)/4
def analytic(mu):
 out=np.zeros((4,4),complex)
 for r0 in itertools.product(*([[-np.pi/2,np.pi/2]]*4)):
  r=np.array(r0);q=r-k
  for nu in range(4):
   L=2*np.cos((p[nu]-q[nu])/2)*Vtx(nu,q,p)
   R=F2(r,q,p,Vtx(mu,r,q),L)
   if mu==nu:
    d=(r[nu]+p[nu])/2;j=(p[nu]-r[nu]+k[nu])/2
    C=-np.cos(j)*np.exp(-1j*d)*Gam@(I4+gamma[nu])
    E=np.exp(-1j*j)*Vtx(nu,r,p)
    R+=F1(r,p,C+E)
   out+=gamma[nu]@R
 return 2*out/V / np.exp(.5j*k[mu])
def finite_trace(mu,nu,delta):
 B=np.array([np.exp(1j*k@x).real for x in sites])
 def first(alpha):
  U=np.tile(np.eye(3),(V,4,1,1))
  for x in sites:U[ind[x],mu]=expT(b,alpha*B[ind[x]])
  o=(0,0,0,0);z=list(o);z[nu]=N-1;z=tuple(z);total=0j
  for x,weights in [(o,np.eye(3)[b]),(z,U[ind[z],nu].T[b])]:
   for d in range(3):
    if abs(weights[d])<1e-15:continue
    Up=U.copy();Um=U.copy();ix=ind[x]
    Up[ix,nu]=expT(d,delta)@U[ix,nu];Um[ix,nu]=expT(d,-delta)@U[ix,nu]
    total+=weights[d]*np.trace(Dmat(Up)-Dmat(Um))/(2*delta)
  return total
 return (first(delta)-first(-delta))/(2*delta)
def analytic_trace(mu,nu):
 out=0j
 for p0 in itertools.product(*([[-np.pi/2,np.pi/2]]*4)):
  p=np.array(p0);q=p-k;r=p+k
  T=F2(p,q,p,Vtx(mu,p,q),2*np.cos((p[nu]-q[nu])/2)*Vtx(nu,q,p))
  T+=F2(p,r,p,2*np.cos((r[nu]-p[nu])/2)*Vtx(nu,p,r),Vtx(mu,r,p))
  if mu==nu:
   T+=F1(p,p,2*np.cos(k[nu]/2)*Gam@(1j*gamma[nu]*np.sin(p[nu])-I4*np.cos(p[nu])))
  out+=np.trace(T)
 return -2*out/V / np.exp(.5j*k[mu])
for mu,nu in [(0,0),(1,1),(1,0),(0,1)]:
 A=analytic_trace(mu,nu);B=finite_trace(mu,nu,1e-3);print(mu,nu,A,B,abs(A-B),flush=True)

```

## Angular x3 numerical quadrature (numpy)
```python
import numpy as np,itertools,time
I2=np.eye(2); Z2=np.zeros((2,2),complex); sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]],complex); sz=np.diag([1,-1]); gamma=[np.block([[Z2,-1j*s],[1j*s,Z2]]) for s in [sx,sy,sz]]+[np.block([[Z2,I2],[I2,Z2]])]
Gam=gamma[0]@gamma[1]@gamma[2]@gamma[3]; I4=np.eye(4, dtype=complex); Pm=(I4-Gam)/2
def scal(x):return np.asarray(x)[...,None,None]
def spec(v):
 v=np.asarray(v);b=-1+np.sum(1-np.cos(v),axis=-1);s=np.sin(v);om=np.sqrt(b*b+np.sum(s*s,axis=-1));H=Gam@(scal(b)*I4+1j*sum(scal(s[...,i])*gamma[i] for i in range(4)));return om,H/scal(om)
def Vtx(mu,r,p):
 c=(r[...,mu]+p[...,mu])/2;return Gam@(scal(np.cos(c))*gamma[mu]-1j*scal(np.sin(c))*I4)
def F1(rS,pS,E):
 wr,Sr=rS;wp,Sp=pS;return Gam@(E-Sr@E@Sp)/scal(2*(wr+wp))
def F2(rS,qS,pS,E,F):
 wr,Sr=rS;wq,Sq=qS;wp,Sp=pS;
 ar=1/((wr+wq)*(wr+wp));aq=1/((wq+wr)*(wq+wp));ap=1/((wp+wr)*(wp+wq))
 EF=E@F;return Gam@(scal(ar-aq-ap)*Sr@EF+scal(-ar+aq-ap)*E@Sq@F+scal(-ar-aq+ap)*EF@Sp+scal(ar+aq+ap)*Sr@E@Sq@F@Sp)/4
def integral(N,d):
 xx=-np.pi+(np.arange(N)+.5)*2*np.pi/N;rr=np.array(list(itertools.product(xx,repeat=4)));out=[]
 for tau,T in [(0,gamma[1]),(2,gamma[0]@gamma[1]@gamma[2])]:
  weighted=0j
  for mu,rho,sF in [(1,0,1),(0,1,-1)]:
   for sk in [-1,1]:
    for sp in [-1,1]:
     k=np.zeros(4);p=np.zeros(4);k[rho]=sk*d;p[tau]=sp*d;ps=spec(p)
     for start in range(0,len(rr),2048):
      r=rr[start:start+2048];q=r-k;rs=spec(r);qs=spec(q);val=np.zeros_like(rs[1])
      for nu in range(4):
       L=2*scal(np.cos((p[nu]-q[:,nu])/2))*Vtx(nu,q,p)
       R=F2(rs,qs,ps,Vtx(mu,r,q),L)
       if mu==nu:
        dd=(r[:,nu]+p[nu])/2;j=(p[nu]-r[:,nu]+k[nu])/2
        C=scal(-np.cos(j)*np.exp(-1j*dd))*(Gam@(I4+gamma[nu]))
        E=scal(np.exp(-1j*j))*Vtx(nu,r,p)
        R=R+F1(rs,ps,C+E)
       val=val+gamma[nu]@R
      weighted += sF*sk*sp*np.trace(T.conj().T@val@Pm,axis1=-2,axis2=-1).sum()/2
  out.append(-weighted/(4*d*d*N**4)) # −CA/2=-1 for radial and spin derivatives
 return out
def quad(N,d):
 xx=-np.pi+(np.arange(N)+.5)*2*np.pi/N;rr=np.array(list(itertools.product(xx,repeat=4)));out=0j;tr=0j
 p0=np.zeros(4);ps=spec(p0);mu=1;nu0=1
 for sk,wt in [(-1,1),(0,-2),(1,1)]:
  k=np.array([sk*d,0.,0.,0.])
  for start in range(0,len(rr),2048):
   r=rr[start:start+2048];q=r-k;t=r+k;rs=spec(r);qs=spec(q);ts=spec(t)
   val=np.zeros_like(rs[1])
   for nu in range(4):
    L=2*scal(np.cos((p0[nu]-q[:,nu])/2))*Vtx(nu,q,p0)
    RR=F2(rs,qs,ps,Vtx(mu,r,q),L)
    if mu==nu:
     dd=(r[:,nu]+p0[nu])/2;j=(p0[nu]-r[:,nu]+k[nu])/2
     CC=scal(-np.cos(j)*np.exp(-1j*dd))*(Gam@(I4+gamma[nu]));EE=scal(np.exp(-1j*j))*Vtx(nu,r,p0)
     RR+=F1(rs,ps,CC+EE)
    val+=gamma[nu]@RR
   out+=wt*np.trace(gamma[1]@val@Pm,axis1=-2,axis2=-1).sum()/2
   # trace term only nu=mu=1 for k along direction0
   Lq=2*scal(np.cos((r[:,nu0]-q[:,nu0])/2))*Vtx(nu0,q,r)
   Lt=2*scal(np.cos((t[:,nu0]-r[:,nu0])/2))*Vtx(nu0,r,t)
   T=F2(rs,qs,rs,Vtx(mu,r,q),Lq)+F2(rs,ts,rs,Lt,Vtx(mu,t,r))
   CC=2*scal(np.cos(k[nu0]/2)+np.zeros(len(r)))*(Gam@(scal(1j*np.sin(r[:,nu0]))*gamma[nu0]-scal(np.cos(r[:,nu0]))*I4))
   T+=F1(rs,rs,CC)
   tr+=wt*np.trace(T,axis1=-2,axis2=-1).sum()
 # color +2 open, -2 trace; quadratic profile -1/2 dk².
 op=-out/(d*d*N**4);tt=tr/(d*d*N**4);rtest=.5*tt-op
 return op,tt,rtest
for N,d in [(8,.01),(12,.01),(16,.01),(20,.01),(16,.005)]:
 t=time.time();r=quad(N,d);print(N,d,r,"x3R",r[2]+.0024195+.0158961716655193,"seconds",round(time.time()-t,2),flush=True)

```

## Exact x3 scalarization (updated)
Derived literal ∂² in soft k1 analytically, combining both trace orders and the original open term before symmetrization. Exact Clifford numerator even in s_i after averaging, reduced via b²+4−Σc²−w²=0, then full symmetric average and b=3−S1, S2=(w²−13+6S1)/2. Result rational with denominator 192 w^9(w+1)^4. Independent direct floating periodic quadrature of the analytic derivative (not finite difference) yields N12 −0.026336919381142406, N20 −0.026400064174816232, N32 −0.0264003719563489, matching prior finite difference. This is an exact integral formula and accurate numerical evidence, not an interval sign certificate for x3. Reproducible scalarization and quadrature code:
```python
import sympy as S
I=S.I;b,w=S.symbols("b w",real=True);ss=S.symbols("s0:4",real=True);cs=S.symbols("c0:4",real=True)
def sign(a,b):return (-1)**sum((a>>i&1)*(b>>j&1) for i in range(4) for j in range(i))
SIG=[[sign(a,b) for b in range(16)] for a in range(16)]
def plus(*xs):
 out={}
 for a in xs:
  for m,c in a.items():out[m]=out.get(m,0)+c
 return out
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():out[i^j]=out.get(i^j,0)+SIG[i][j]*x*y
 return out
def scale(a,c):return {m:x*c for m,x in a.items()}
def prod(*xs):
 o={0:S.Integer(1)}
 for x in xs:o=mul(o,x)
 return o
unit={0:S.Integer(1)};G={15:S.Integer(1)};gam=[{1<<i:S.Integer(1)} for i in range(4)];H=mul(G,{0:b,**{1<<i:I*ss[i] for i in range(4)}});Sp=scale(G,-1)
ar=1/(2*w*(w+1));aq=ar;ap=1/(w+1)**2
A=ar-aq-ap;B=-ar+aq-ap;C=-ar-aq+ap; D=ar+aq+ap; den=4*w**5*(w+1)**3
def proj(z,mask):
 za=mul({mask:SIG[mask][mask]},z);return za.get(0,0)-za.get(15,0)
def calc(mu,rho,tau):
 E=mul(G,{1<<mu:cs[mu],0:-I*ss[mu]}); wqk=-ss[rho]*(b+cs[rho])/w
 Hk=scale(mul(G,{0:ss[rho],1<<rho:I*cs[rho]}),-1)
 Sp_p=scale(mul(G,gam[tau]),I)
 ar_k=-ar*wqk/(2*w);aq_k=-aq*wqk*(1/(2*w)+1/(w+1));ap_k=-ap*wqk/(w+1)
 Ak=ar_k-aq_k-ap_k; Bk=-ar_k+aq_k-ap_k; Ck=-ar_k-aq_k+ap_k;Dk=ar_k+aq_k+ap_k
 out=0;mask=2 if tau==0 else 7
 for nu in range(4):
  F=mul(G,{1<<nu:1+cs[nu],0:-I*ss[nu]});Fp=scale(G,-I) if nu==tau else {};Fk=mul(G,{1<<nu:ss[nu],0:I*cs[nu]}) if nu==rho else {}
  FF=plus(mul(Fp,Sp),mul(F,Sp_p));FFk=mul(Fk,Sp_p)
  terms=[
   (Ak/w,[H,E,Fp]),(Bk/w,[E,H,Fp]),
   (B/w,[E,Hk,Fp]),(-B*wqk/w**2,[E,H,Fp]),
   (Ck,[E,FF]),(C,[E,FFk]),
   (Dk/w**2,[H,E,H,FF]),(D/w**2,[H,E,Hk,FF]),
   (-D*wqk/w**3,[H,E,H,FF]),(D/w**2,[H,E,H,FFk])]
  for coeff,args in terms:
   c=S.cancel(coeff*den/4)
   assert S.denom(c)==1 or not S.denom(c).has(w)
   zz=proj(prod(gam[nu],G,*args),mask)
   out+=S.expand(c*zz)
 pp=S.Poly(out,*ss);res=0
 for ex,co in pp.terms():
  if not any(i%2 for i in ex):res+=co*S.prod((1-c*c)**(i//2) for c,i in zip(cs,ex))
 return S.expand(res)

import itertools
rho=0;mu=1
wk=-ss[rho]*(b+cs[rho])/w
wkk=cs[rho]*(b+cs[rho])/w-ss[rho]**2*(b+cs[rho])**2/w**3
Hk=scale(mul(G,{0:ss[rho],1<<rho:I*cs[rho]}),-1)
Hkk=mul(G,{0:cs[rho],1<<rho:-I*ss[rho]})
# represent sign derivative as list coeff and poly
S0=[(1/w,H)]
S1=[(1/w,Hk),(-wk/w**2,H)]
S2=[(1/w,Hkk),(-2*wk/w**2,Hk),(-wkk/w**2+2*wk**2/w**3,H)]
DEN=4*w**9*(w+1)**4
def coeffs(z):
 u=S.Symbol('u'); rr=1/((w+u)*(w+z));qq=1/((w+u)*(u+z));pp=1/((w+z)*(u+z))
 fs=[rr-qq-pp,-rr+qq-pp,-rr-qq+pp,rr+qq+pp];out=[]
 for f in fs:out.append([S.cancel(f.subs(u,w)),S.cancel(S.diff(f,u).subs(u,w)*wk),S.cancel(S.diff(f,u,2).subs(u,w)*wk**2+S.diff(f,u).subs(u,w)*wkk)])
 return out
def jetprod(factors):
 # factors each [(order, scalar poly terms)]
 out=[(1,[])]
 for terms in factors:
  new=[]
  for order0,c0,polys0 in [(q[0],q[1],q[2]) for q in []]: pass
 return out
def Jmat(P):return [[(1,P)],[],[]]
def expansion2(factors):
 out=[]
 for orders in itertools.product(range(3),repeat=len(factors)):
  if sum(orders)!=2:continue
  for terms in itertools.product(*[a[k] for a,k in zip(factors,orders)]):
   mult=2
   for k in orders:mult/= (1 if k<2 else 2)
   co=S.Rational(int(mult))*S.prod(t[0] for t in terms)
   out.append((co,[t[1] for t in terms]))
 return out
def num2(z,E,F,trace=False,nu=0):
 coef=coeffs(z); Sr0=[[ (1/w,H)],[],[]]; Sp0=[[ (1/w,H)],[],[]] if trace else [[(1,Sp)],[],[]]
 Sq=[S0,S1,S2]
 EE=Jmat(E);FF=F
 terms=[]
 for idx,factors in enumerate([[Sr0,EE,FF],[EE,Sq,FF],[EE,FF,Sp0],[Sr0,EE,Sq,FF,Sp0]]):
  a=[[ (coef[idx][k],unit)] for k in range(3)]
  terms+=expansion2([a]+factors)
 out=0
 for co,args in terms:
  cc=S.cancel(co*DEN/4);assert not S.denom(cc).has(w),S.denom(cc)
  if trace: zz=prod(G,*args).get(0,0)*4
  else: zz=proj(prod(gam[nu],G,*args),2)
  out+=S.expand(cc*zz)
 return out
E=mul(G,{1<<mu:cs[mu],0:-I*ss[mu]});out=0
for nu in range(4):
 F=mul(G,{1<<nu:1+cs[nu],0:-I*ss[nu]})
 Fk=mul(G,{1<<nu:ss[nu],0:I*cs[nu]}) if nu==rho else {}
 Fkk=mul(G,{1<<nu:-cs[nu],0:I*ss[nu]}) if nu==rho else {}
 out+=num2(1,E,[[(1,F)],[(1,Fk)],[(1,Fkk)]],False,nu)
# r_test includes half trace ttest, open sign negative of quadratic coeff -> + open second derivative;
# trace both orders, each L=2E, trace spin factor4 included in num2; times 2 after half trace
tr=2*num2(w,E,Jmat(E),True,mu)
def even_poly(num):
 pp=S.Poly(S.expand(num),*ss);res=0
 for ex,co in pp.terms():
  if not any(i%2 for i in ex):res+=co*S.prod((1-c*c)**(i//2) for c,i in zip(cs,ex))
 return S.expand(res)
rt=even_poly(out+tr)
rxy=S.expand(-(calc(1,0,0)-calc(0,1,0))) # x2−x1 times den_old
x3=S.expand(rt+rxy*S.cancel(DEN/den))
# reduce w² relation using b as variable
rel=b*b+4-sum(c*c for c in cs)-w*w
red=S.factor(S.rem(x3,rel,b));print("x3 reduced degree",S.Poly(red,*cs).total_degree(),flush=True)
perms=list(itertools.permutations(cs));avg=S.expand(sum(red.xreplace(dict(zip(cs,p))) for p in perms)/24)
expr,rem,gens=S.symmetrize(avg,list(cs),formal=True);assert rem==0
e1,e2,e3,e4=[v for v,p in gens];expr=S.factor(expr.subs(b,3-e1).subs(e2,(w*w-13+6*e1)/2));print("X3 eval",flush=True)
import numpy as np
f=S.lambdify((e1,e3,e4,w),expr/DEN,"numpy")
for n in [12,20,32]:
 z=np.cos(-np.pi+(np.arange(n)+.5)*2*np.pi/n)
 a,b1,c,d=np.meshgrid(z,z,z,z,indexing="ij")
 u1=a+b1+c+d;u2=a*b1+a*c+a*d+b1*c+b1*d+c*d;u3=a*b1*c+a*b1*d+a*c*d+b1*c*d;u4=a*b1*c*d
 W=np.sqrt(13-6*u1+2*u2)
 print(n,np.mean(f(u1,u3,u4,W)),flush=True)

```

## X3 numeric sign certificate from analytic derivative (updated)
The exact even-sine/symmetric analytic derivative above is now interval integrated. Improved strip width 9/50=.18: for real x_i=sin²(Re r_i/2), write complex x_i'=x_i+δ_i+i b_i with δ_i=(2x_i−1)(cosh(Im r_i)−1)/2, |δ_i|≤d=.0085, b_i=sin(Re r_i)sinh(Im r_i)/2, |b_i|≤.182 sqrt(x_i(1−x_i)). The real part of ω²=1+8Σ_{i<j}x_i'x_j' satisfies
 Re ω² ≥ 1−48d²−(24d+12*.182²) Σx_i+8Σ_{i<j}x_ix_j.
Indeed δ linear terms ≥−dΣ_{i<j}(x_i+x_j), δ_iδ_j≥−d², and |b_i b_j|≤.182²(x_i+x_j)/2. Use Σ x_i x_j≥max(0,Σx_i−1) (second Bonferroni for independent events, or direct endpoint concentration). Then Reω²>.395, Reω>.62, |ω|<7.06. The elementary trigonometric inequalities cosh(.18)<1.017, sinh(.18)<.182 follow from positive Taylor tails. Thus principal square-root branch analytic and periodic there.
For the original unsymmetrized x3 integrand, bound literal Clifford operators in complex operator norm. ||H||<12, ||H' ||,||H''||<3, |ω'|<14, |ω''|<300; S0=H/ω bounded20, S′ bounded450, S″ bounded30000 by the explicit derivative formula in exact generator. E<3,F<4,F′,F″<3 (open; trace F=E and independent k). Each of A,B,C,D from F2ord has absolute value≤3, first k derivative≤84 and second≤5400, using the denominators ≥1.24, each reciprocal product derivative in ω_q ≤2 and second≤6. For any of four open products before scalar coefficients and /4 the bounds on P,P′,P″ are 4800,111600,7365600, using at most Sr20, E3, Sq20, F4 and Sp=1. Total second derivative ≤5400*4800+168*111600+3*7365600=66765600. Sum four products /4, four γν terms and chiral coefficient test (operator norm≤1) ≤267062400. Trace case Sp≤20 instead, trace spin≤4, two original Fréchet orders and half-trace/color/radial factors as in exact generator give ≤10682496000. Add x2−x1, each simple rational integral sup <100000 on same strip by triangle inequality. Symmetric permutation and even-sine projection are convex averages of strip-preserving sign flips, so sup integrand <2×10^10. No estimate relies on cancellation among large polynomial monomials.
N192 periodic midpoint alias error ≤M[(1+2/(exp(.18*192)−1))^4−1]. Exact positive rational Taylor through 200 terms gives exp(864/25)>10^15. Thus error ≤160000000000000000000000000000160000000000000000000000000/999999999999996000000000000005999999999999996000000000000001 <.000160000000000001. Node sum certificate (outward rounded IEEE binary64 representable intervals, exact rational initial cos endpoints, strict squared-root interval verification, exact integer dyadic sum) yields lower −821814031408512097/31128880624384868352, upper −2465442082686522505/93386641873154605056. Thus −.026560372096 < x3_R < −.026240371972; sign negative. This certifies the mathematical literal free integral, not the separately conditional native stationary transfer nor physical force quotient. In β breaking coordinates −2x3_R lies (.052480743944,.053120744192).
The following independent interval implementation only uses IEEE binary64 directed nextafter enclosures (not a heuristic floating error estimate). Coefficient list generated by exact SymPy expansion of 192*w**9*(w+1)**4 times the displayed rational expr/DEN, integer coefficients verified; use the exact generator above and p=Poly(...,e1,e3,e4,w). Each operation forms outward enclosure of rounded binary64 operations; square-root interval additionally certified by outward squaring. Dyadic node sum uses exact multiplication by 2^40, floor lower and ceil upper, strict |v|<2^17 ensures ×24 integer safe. Python integer sums avoid fixed-width total accumulation. The max node interval width observed 2.0655896770804816e−8; average widths about1.24e−10. Reproducible:
```python
import numpy as np, itertools, math, time
from fractions import Fraction as F
from collections import Counter,defaultdict
terms=[[[5,0,0,4],-16800],[[5,0,0,3],-67200],[[5,0,0,2],-100800],[[5,0,0,1],-67200],[[5,0,0,0],-16800],[[4,1,0,4],4480],[[4,1,0,3],17920],[[4,1,0,2],26880],[[4,1,0,1],17920],[[4,1,0,0],4480],[[4,0,1,4],-6720],[[4,0,1,3],-26880],[[4,0,1,2],-40320],[[4,0,1,1],-26880],[[4,0,1,0],-6720],[[4,0,0,6],-5760],[[4,0,0,5],-30720],[[4,0,0,4],277440],[[4,0,0,3],1271040],[[4,0,0,2],1947360],[[4,0,0,1],1303680],[[4,0,0,0],325920],[[3,2,0,4],1120],[[3,2,0,3],4480],[[3,2,0,2],6720],[[3,2,0,1],4480],[[3,2,0,0],1120],[[3,1,0,6],-480],[[3,1,0,5],128],[[3,1,0,4],-73088],[[3,1,0,3],-295040],[[3,1,0,2],-443360],[[3,1,0,1],-295680],[[3,1,0,0],-73920],[[3,0,1,6],-640],[[3,0,1,5],-5632],[[3,0,1,4],108192],[[3,0,1,3],464000],[[3,0,1,2],704000],[[3,0,1,1],470400],[[3,0,1,0],117600],[[3,0,0,8],-328],[[3,0,0,7],-4000],[[3,0,0,6],111880],[[3,0,0,5],586560],[[3,0,0,4],-1419880],[[3,0,0,3],-8747360],[[3,0,0,2],-13896440],[[3,0,0,1],-9367680],[[3,0,0,0],-2341920],[[2,2,0,5],512],[[2,2,0,4],-15872],[[2,2,0,3],-66560],[[2,2,0,2],-100640],[[2,2,0,1],-67200],[[2,2,0,0],-16800],[[2,1,1,4],2240],[[2,1,1,3],8960],[[2,1,1,2],13440],[[2,1,1,1],8960],[[2,1,1,0],2240],[[2,1,0,8],-104],[[2,1,0,7],-608],[[2,1,0,6],-432],[[2,1,0,5],-29024],[[2,1,0,4],282064],[[2,1,0,3],1301280],[[2,1,0,2],1996920],[[2,1,0,1],1337280],[[2,1,0,0],334320],[[2,0,1,7],-320],[[2,0,1,6],17720],[[2,0,1,5],107936],[[2,0,1,4],-528856],[[2,0,1,3],-2691840],[[2,0,1,2],-4184160],[[2,0,1,1],-2808960],[[2,0,1,0],-702240],[[2,0,0,10],6],[[2,0,0,9],-168],[[2,0,0,8],11210],[[2,0,0,7],91888],[[2,0,0,6],-581938],[[2,0,0,5],-3411352],[[2,0,0,4],2691662],[[2,0,0,3],28815120],[[2,0,0,2],47796780],[[2,0,0,1],32474400],[[2,0,0,0],8118600],[[1,2,0,6],-1600],[[1,2,0,5],-9472],[[1,2,0,4],90112],[[1,2,0,3],410880],[[1,2,0,2],629120],[[1,2,0,1],421120],[[1,2,0,0],105280],[[1,1,1,5],1024],[[1,1,1,4],-38464],[[1,1,1,3],-160000],[[1,1,1,2],-241600],[[1,1,1,1],-161280],[[1,1,1,0],-40320],[[1,1,0,9],-32],[[1,1,0,8],1980],[[1,1,0,7],2992],[[1,1,0,6],-20312],[[1,1,0,5],2736],[[1,1,0,4],-526476],[[1,1,0,3],-2206560],[[1,1,0,2],-3340440],[[1,1,0,1],-2231040],[[1,1,0,0],-557760],[[1,0,2,4],6720],[[1,0,2,3],26880],[[1,0,2,2],40320],[[1,0,2,1],26880],[[1,0,2,0],6720],[[1,0,1,8],588],[[1,0,1,7],6576],[[1,0,1,6],-94416],[[1,0,1,5],-516528],[[1,0,1,4],997148],[[1,0,1,3],6703520],[[1,0,1,2],10742280],[[1,0,1,1],7253120],[[1,0,1,0],1813280],[[1,0,0,12],-2],[[1,0,0,11],-8],[[1,0,0,10],-79],[[1,0,0,9],7276],[[1,0,0,8],-43506],[[1,0,0,7],-410308],[[1,0,0,6],1201598],[[1,0,0,5],8214044],[[1,0,0,4],-594634],[[1,0,0,3],-46446100],[[1,0,0,2],-80873375],[[1,0,0,1],-55409480],[[1,0,0,0],-13852370],[[0,2,0,7],64],[[0,2,0,6],10016],[[0,2,0,5],49600],[[0,2,0,4],-117480],[[0,2,0,3],-727520],[[0,2,0,2],-1156280],[[0,2,0,1],-779520],[[0,2,0,0],-194880],[[0,1,1,6],-1800],[[0,1,1,5],-18720],[[0,1,1,4],69120],[[0,1,1,3],381600],[[0,1,1,2],599400],[[0,1,1,1],403200],[[0,1,1,0],100800],[[0,1,0,10],180],[[0,1,0,9],-112],[[0,1,0,8],-9394],[[0,1,0,7],-20120],[[0,1,0,6],32830],[[0,1,0,5],164784],[[0,1,0,4],548706],[[0,1,0,3],1357560],[[0,1,0,2],1826190],[[0,1,0,1],1189440],[[0,1,0,0],297360],[[0,0,2,5],3072],[[0,0,2,4],-14592],[[0,0,2,3],-76800],[[0,0,2,2],-120000],[[0,0,2,1],-80640],[[0,0,2,0],-20160],[[0,0,1,9],576],[[0,0,1,8],-2864],[[0,0,1,7],-24000],[[0,0,1,6],145640],[[0,0,1,5],776288],[[0,0,1,4],-533088],[[0,0,1,3],-6183520],[[0,0,1,2],-10298680],[[0,0,1,1],-7002240],[[0,0,1,0],-1750560],[[0,0,0,12],-54],[[0,0,0,11],344],[[0,0,0,10],1176],[[0,0,0,9],-18712],[[0,0,0,8],50834],[[0,0,0,7],544112],[[0,0,0,6],-870352],[[0,0,0,5],-7234480],[[0,0,0,4],-2450090],[[0,0,0,3],29581000],[[0,0,0,2],54417400],[[0,0,0,1],37617720],[[0,0,0,0],9404430]]
def atan_int(q,n):
 s=sum((F(1,(-1 if j%2 else 1)*(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
 nxt=F(1,(-1 if n%2 else 1)*(2*n+1)*q**(2*n+1));return min(s,s+nxt),max(s,s+nxt)
p5=atan_int(5,50);p239=atan_int(239,20);pi=(16*p5[0]-4*p239[1],16*p5[1]-4*p239[0])
def cos_int_point(x,n=32):
 t=F(1);s=t
 for j in range(1,n+1):
  t=-t*x*x/F((2*j-1)*(2*j));s+=t
 nxt=-t*x*x/F((2*n+1)*(2*n+2));return min(s,s+nxt),max(s,s+nxt)
def dn(x):return np.nextafter(x,-np.inf)
def up(x):return np.nextafter(x,np.inf)
def add(a,b):return dn(a[0]+b[0]),up(a[1]+b[1])
def neg(a):return -a[1],-a[0]
def mul(a,b):
 x=a[0]*b[0];y=a[0]*b[1];z=a[1]*b[0];t=a[1]*b[1]
 return dn(np.minimum(np.minimum(x,y),np.minimum(z,t))),up(np.maximum(np.maximum(x,y),np.maximum(z,t)))
def mulpos(a,b):
 return dn(np.where(a[0]<0,a[0]*b[1],a[0]*b[0])),up(np.where(a[1]>0,a[1]*b[1],a[1]*b[0]))
def num(a,n):
 return (dn(a[0]*n),up(a[1]*n)) if n>=0 else (dn(a[1]*n),up(a[0]*n))
def sumint(vals):
 out=(0.,0.)
 for v in vals:out=add(out,v)
 return out
def divpos(a,b):
 assert np.all(b[0]>0)
 return dn(np.where(a[0]<0,a[0]/b[0],a[0]/b[1])),up(np.where(a[1]>0,a[1]/b[0],a[1]/b[1]))
def sqrt(a):
 assert np.all(a[0]>0)
 lo=dn(np.sqrt(a[0]));hi=up(np.sqrt(a[1]))
 # certify squared endpoints by outward rounded exact binary multiplication
 while np.any(up(lo*lo)>a[0]):lo=np.where(up(lo*lo)>a[0],dn(lo),lo)
 while np.any(dn(hi*hi)<a[1]):hi=np.where(dn(hi*hi)<a[1],up(hi),hi)
 return lo,hi
def power(a,k):
 o=(1.,1.)
 for _ in range(k):o=mul(o,a)
 return o
def nodes(n):
 lo=[];hi=[]
 for j in range(n//2):
  p=F(2*j+1,n)*pi[0];q=F(2*j+1,n)*pi[1];a=cos_int_point(q)[0];b=cos_int_point(p)[1]
  L=float(a);H=float(b)
  while F.from_float(L)>a:L=float(dn(L))
  while F.from_float(H)<b:H=float(up(H))
  assert F.from_float(L)<=a<=b<=F.from_float(H)
  lo.append(L);hi.append(H)
 return np.array(lo),np.array(hi)
groups=defaultdict(dict)
for ex,co in terms:groups[tuple(ex[:3])][ex[3]]=co
def calc(N,chunk=32768):
 C=nodes(N);X=num(add((1.,1.),neg(C)),.5);n=N//2
 table=itertools.combinations_with_replacement(range(n),4);D=1<<40;lo=hi=count=0;start=time.time();j=0;maxwid=0
 while True:
  batch=list(itertools.islice(table,chunk))
  if not batch:break
  idx=np.array(batch,dtype=np.int64);ix=list(idx.T)
  c=[(C[0][i],C[1][i]) for i in ix];x=[(X[0][i],X[1][i]) for i in ix]
  s1=sumint(c);s3=sumint([mul(mul(c[a],c[b]),c[d]) for a,b,d in itertools.combinations(range(4),3)]);s4=mul(mul(c[0],c[1]),mul(c[2],c[3]))
  P=sumint([mul(x[a],x[b]) for a,b in itertools.combinations(range(4),2)]);w2=add((1.,1.),num(P,8));w=sqrt(w2);wp=add(w,(1.,1.))
  S1=[power(s1,k) for k in range(6)];S3=[power(s3,k) for k in range(3)];S4=[power(s4,k) for k in range(3)]
  out=(0.,0.)
  for (a,b,c0),coef in groups.items():
   H=(0.,0.)
   for k in range(max(coef),-1,-1):
    v=float(coef.get(k,0));assert abs(v)<2**53
    H=add(mulpos(H,w),(v,v))
   H=mul(mul(mul(H,S1[a]),S3[b]),S4[c0]);out=add(out,H)
  den=num(mul(power(w,9),power(wp,4)),192);v=divpos(out,den)
  assert np.all(np.isfinite(v));maxwid=max(maxwid,float(np.max(v[1]-v[0])))
  assert np.max(abs(v[0]))<2**17 and np.max(abs(v[1]))<2**17
  m=np.full(len(batch),24,dtype=np.int64);i0,i1,i2,i3=ix
  m=np.where((i0==i1)|(i1==i2)|(i2==i3),12,m)
  m=np.where((i0==i1)&(i2==i3),6,m)
  m=np.where((i0==i2)|(i1==i3),4,m);m=np.where(i0==i3,1,m)
  vlo=np.floor(v[0]*D).astype(np.int64);vhi=np.ceil(v[1]*D).astype(np.int64)
  # individual ×m within signed int64 by bounds; Python sum robust
  lo+=sum(map(int,vlo*m));hi+=sum(map(int,vhi*m));count+=int(np.sum(m))
  j+=1
  if j%20==0:print("chunks",j,"count",count,"time",time.time()-start,flush=True)
 assert count==n**4
 print("RESULT",N,"lo",F(lo,D*n**4),"hi",F(hi,D*n**4),"decimal",lo/(D*n**4),hi/(D*n**4),"max_width",maxwid,"time",time.time()-start,flush=True)
calc(192)
```

Independent exact-code replay of x1 and updated x3 certificate: x1 symmetric numerator identity PASS, n192 exact endpoints −14809034096575764995477/6120186961799060196950016 and −236944545545210197082351/97922991388784963151200256. Literal trace finite transverse residual 1.19e−8. New x3 symbolic polynomial evaluation matches N12 −.026336919381142406, N20 −.026400064174816232, N32 −.0264003719563489. Exact outward-rounded n192 interval sum reproduces endpoints −821814031408512097/31128880624384868352 and −2465442082686522505/93386641873154605056. Author's analytic strip bound gives error <.000160000000000001, hence negative x3 and conditional breaking coordinate −2x3 in (.052480743944,.053120744192). This is independent executable replay and exact finite integral arithmetic; native stationary transfer and force quotient remain the separate hypotheses above. No full sixth row or grade.
