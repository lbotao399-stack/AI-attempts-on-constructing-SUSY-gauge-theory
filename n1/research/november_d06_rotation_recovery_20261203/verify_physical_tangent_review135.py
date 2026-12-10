#!/usr/bin/env python3
"""Independent finite real rational tests of the R135 tangent/charged Gram algebra.
The analytic operator domains, physical moment and Fourier bounds are reviewed in the note.
These finite matrix analogues retain the full intermediate sector, but are not a SYM simulation.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
import random, math
import sympy as sp

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203/'
pins={
 'r133_research/diagonal_tangent133.md':'3107243a7e4332a9d8fe53f532a48e708c14ee72',
 'r134_research/log_tangent134.md':'2f87a8189389c552def6e1a93af3829378ee8929',
 'r113_research/electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
 'r116_research/hessian_candidate116.md':'08adb4dee4839c4e14df91edc954df05e4445e87',
 'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
 'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
 'r115_research/electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
 'r114_research/electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
}
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for path,h in pins.items():
 n=Path(path).name
 assert any(p.is_file() and blob(p)==h for p in [here/n,here.parent/path,here.parent/'r134_leads/replay_repo'/scope/n]),path

R=sp.Rational
rng=random.Random(135074)
n=4; I=sp.eye(n)
# Rational orthogonal matrices from plane rotations, not merely diagonal/commuting examples.
rots=[(R(3,5),R(4,5)),(R(5,13),R(12,13)),(R(7,25),R(24,25))]
counts={'tangent':0,'metric':0,'gram':0,'resolvent':0,'series_vector':0,'coherent_parseval':0,'sqrt_error':0,'scalar_series':0,'thermal':0,'negative_schur_gram':0,'midpoint_gram':0,'midpoint_pivot':0}
for trial in range(10):
 O=I
 for z in range(6):
  i,j=rng.sample(range(n),2);c,s=rots[rng.randrange(len(rots))];V=I.copy()
  V[i,i]=V[j,j]=c;V[i,j]=-s;V[j,i]=s;O=V*O
 assert O.T*O==I
 k=sp.diag(2,2,3,3);K=k*k
 # A charged generator P commutes central K but not true C=JJ*.
 P=sp.zeros(n); P[0,1]=R(trial+1,7); P[1,0]=-P[0,1];P[2,3]=R(2,5);P[3,2]=-P[2,3]
 assert P.T==-P and P*K==K*P
 l=[R(1),R(9,16),R(1,4),R(1,9)]  # two close ordered pairs + distant full intermediate states
 J=k.inv()*O*sp.diag(*[sp.sqrt(x) for x in l]); Ji=J.inv(); C=J*J.T
 X=k*C*k; Y=J.T*k; T=J.T*K*J
 assert T==sp.diag(*l) and X==Y.T*Y
 a=Ji*P*J; G=Ji*(P*J-J*P); D=(a-a.T)/2; S=(a+a.T)/2
 assert a==P+G and D==P+(G-G.T)/2 and S==(G+G.T)/2
 assert T*a==-a.T*T and T*D-D*T==-(T*S+S*T)
 counts['metric']+=3
 H=Ji*(P*(P*C-C*P)-(P*C-C*P)*P)*Ji.T
 assert H==a*a+a.T*a.T+2*a*a.T
 beta=R(11+trial)
 E=(a*a+a.T*a.T)/(4*beta)-H/(8*beta)
 assert E==D*D/(2*beta)-(D*S-S*D)/(4*beta)
 # Literal normalized midpoint-to-site tangent, with actual unbounded-order analogue Q=P^2.
 B=sp.diag(R(3,5),R(3,5),R(7,11),R(7,11))
 A=P*P/(2*beta)-3*B/8
 C1=-R(1,5)*C-(P*(P*C-C*P)-(P*C-C*P)*P)/(8*beta)
 L=Ji*A*J
 Xdot=(A*X+X*A)/2+k*C1*k
 assert Xdot==Y.T*(Ji*C1*Ji.T+(L+L.T)/2)*Y
 counts['tangent']+=3
 # Complementary midpoint version, using actual X eigenvectors ψ_i=O e_i
 # and the whole charged intermediate matrix X before any projection.
 assert X*O==O*T
 comm=P*(P*X-X*P)-(P*X-X*P)*P
 assert comm==k*(P*(P*C-C*P)-(P*C-C*P)*P)*k
 Edot=(P*P*X+X*P*P)/(4*beta)-comm/(8*beta)
 assert Edot==(P*P*X+X*P*P+2*P*X*P)/(8*beta)
 for i,j in product(range(n),repeat=2):
  sqrtli,sqrtlj=sp.sqrt(l[i]),sp.sqrt(l[j]); ch=(l[i]+l[j])/(2*sqrtli*sqrtlj)
  pi=P*O[:,i];pj=P*O[:,j]
  first=(pj.T*pi)[0]; second=(pj.T*X*pi)[0]/(sqrtli*sqrtlj)
  eji=(O[:,j].T*Edot*O[:,i])[0]/(sqrtli*sqrtlj)
  direct=-(ch*first+second)/(4*beta)
  gram=-(first+second)/(4*beta)
  assert eji==direct
  assert eji-gram==(ch-1)*(O[:,j].T*P*P*O[:,i])[0]/(4*beta)
  counts['midpoint_gram']+=2
 for i,j in product(range(n),repeat=2):
  for m in range(n):
   assert S[m,i]==(l[i]-l[m])/(l[i]+l[m])*D[m,i]
   counts['metric']+=1
  # The full intermediate Hilbert sum; do not discard m outside a chosen test roster.
  w=lambda m,i:2*l[m]/(l[i]+l[m])
  exp=-sum((w(m,i)+w(m,j))/2*D[m,j]*D[m,i] for m in range(n))/(2*beta)
  assert E[j,i]==exp
  counts['gram']+=1
 for i in range(n):
  g=l[i]*(T+l[i]*I).inv()
  res=(T+l[i]*I).inv()
  assert D*g-g*D==-l[i]*res*(T*S+S*T)*res
  counts['resolvent']+=1
  for ell in range(1,5):
   assert D*g**ell-g**ell*D==sum((g**k*(D*g-g*D)*g**(ell-1-k) for k in range(ell)),sp.zeros(n))
   v=-D*(I-g)*g**ell*D[:,i]
   for j in range(n):
    assert v[j]==sum(D[m,j]*(1-g[m,m])*g[m,m]**ell*D[m,i] for m in range(n))
    counts['series_vector']+=1
 # For three real source profiles on four stored sites, include cancellations before Parseval.
 # Orthogonal Hadamard roster gives exact discrete normalized Parseval for complex vectors too.
 coeff=sp.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
 vecs=[sp.Matrix([R(rng.randrange(-9,10),5)+sp.I*R(rng.randrange(-9,10),11) for k in range(n)]) for j in range(n)]
 vv=[sum((coeff[p,x]*vecs[x] for x in range(n)),sp.zeros(n,1)) for p in range(n)]
 assert sp.expand(sum((v.conjugate().T*v)[0] for v in vv)-sum((v.conjugate().T*v)[0] for v in vecs))==0
 counts['coherent_parseval']+=1
# Each negative Gram, after multiplication entrywise by a positive rank-one log-resolvent
# kernel, remains a negative Gram. This independently checks a finite sum version of
# the exact positive integral in the analytic note (not a quadrature equality to log).
for trial in range(20):
 V=sp.Matrix(n,n,lambda i,j:R(rng.randrange(-8,9),7)); C=V.T*V
 lam=sp.diag(R(1),R(3,4),R(1,3),R(1,7)); Neg=-C
 for t in (R(0),R(2,13),R(5,7),R(3)):
  # Positive congruence by diagonal sqrt(lam)/(lam+t). Roots are kept exact.
  d=sp.diag(*[sp.sqrt(lam[i,i])/(lam[i,i]+t) for i in range(n)])
  G=d*sp.ones(n)*d
  Schur=Neg.multiply_elementwise(G)
  assert sp.simplify(Schur+d*C*d)==sp.zeros(n)
  assert sp.simplify(Schur+(V*d).T*(V*d))==sp.zeros(n)
  counts['negative_schur_gram']+=1
# Exact square-root error factor (1-g_i), not an absolute-entry term-by-term spatial bound.
for li,lj,lm in product([R(1),R(3,4),R(9,16),R(1,3),R(1,7)],repeat=3):
 if li<lj or lj/li<R(1,2):continue
 delta=lj/li-1;g=li/(lm+li);wi=2*lm/(lm+li);wj=2*lm/(lm+lj)
 x=(sp.sqrt(wi)-sp.sqrt(wj))**2/2
 y=(1-g)*(1-(1+delta*g)**(-R(1,2)))**2
 assert sp.simplify(x-y)==0
 assert wi/(1+delta*g)==wj
 counts['sqrt_error']+=2
# Independent coefficient formula and geometric radius bound for the power series after l>=2.
for l in range(1,25):
 a=sum(sp.binomial(-R(1,2),k)*sp.binomial(-R(1,2),l-k) for k in range(1,l))
 ref=(-1)**l*(1-2*R(math.comb(2*l,l),4**l))
 assert a==ref and abs(a)<=1
 if l==1:assert a==0
 counts['scalar_series']+=1
# h^5 min(1,W²/h²) <= W² H³, and explicitly W^5 for H<=W.
for W,H,h in product([F(1,13),F(1,7),F(1,3)], [F(1,9),F(1,5),F(1,2)], [F(i,36) for i in range(1,20)]):
 if h<=H:
  val=h**5*min(F(1),W**2/h**2)
  assert val<=W**2*H**3
  if H<=W:assert val<=W**5
  counts['thermal']+=1
# Exact positive midpoint Fourier strict multiplier s/(s+x) and hard pivot.
for q,N,x in product([F(1,2),F(3,4),F(7,8),F(15,16)], [4,6,10], [F(1),F(2),F(3)]):
 s=(1-q)**2/q; rho=(1-q**N)*(1+q)/(1-q)
 assert rho*s/(s+x)==(1-q**N)*(1-q*q)/((1-q)**2+q*x)
 assert s/(s+x)>=s/4  # all chosen s<=1/2 and x<=3
 counts['midpoint_pivot']+=2
# R130 gamma < 2/5, so W<=C N^-1/2 pays (H')³/B0<=W² N^(5gamma/2).
gamma=F(1695952274766236,10**18)
assert gamma>0 and 5*gamma/2<1
print('PASS',len(pins),'actual source pins; independent rational fixtures:',counts)
