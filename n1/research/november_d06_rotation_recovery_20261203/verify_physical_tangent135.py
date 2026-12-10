#!/usr/bin/env python3
"""Exact finite source algebra, genuine input hashes, not a Wilson spectral solve.

The differential checks retain the true relative product-rule signs; the
finite spectral fixtures stress noncommutativity, internal charged resolution,
variable external q, and the weighted full Parseval guard. The analytic
uniform source theorem is in physical_tangent135.md, separately reviewed.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import hashlib
import sympy as sp

here=Path(__file__).resolve().parent
root=here.parent
repo=here.parents[2]
scope='n1/research/november_d06_rotation_recovery_20261203/'
pins={
 'r113_research/electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
 'r114_research/electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
 'r115_research/electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
 'r116_research/hessian_candidate116.md':'08adb4dee4839c4e14df91edc954df05e4445e87',
 'r117_research/flip117.md':'2f262908c32852321d5754cd941755124641bc73',
 'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
 'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
 'r133_research/diagonal_tangent133.md':'3107243a7e4332a9d8fe53f532a48e708c14ee72',
 'r134_research/log_tangent134.md':'2f87a8189389c552def6e1a93af3829378ee8929',
 'n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998',
}
def gitblob(b):
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for p,h in pins.items():
 name=Path(p).name
 native=p if p.startswith('n1/') else scope+name
 candidates=[root/p,here/name,repo/native,repo.parent/'historical'/native,
             root/'r134_leads/replay_repo'/native,root/'r133_leads/replay_repo'/native]
 assert any(c.is_file() and gitblob(c.read_bytes())==h for c in candidates),(p,h)

rng=Random(135042)
checks=defaultdict(int)
Q=sp.Rational

def eq(x,y,k):
 if isinstance(x,sp.MatrixBase):
  assert x.shape==y.shape
  assert all(sp.simplify(v)==0 for v in x-y),k
 else:
  assert sp.simplify(x-y)==0,k
 checks[k]+=1

def rat():
 return Q(rng.randrange(-4,5),rng.choice([1,2,3,5,7]))

def matrix(n):
 return sp.Matrix(n,n,lambda i,j:rat())

def invmat(n):
 while True:
  j=matrix(n)
  if j.det(): return j

def sqnorm(v):
 return sum(abs(z)**2 for z in v)

# Exact differential jets of a noncommuting Cholesky J, not independent
# fabricated Hessian and relative connection coefficients.
for n,trial in product([2,3,4],range(8)):
 J,J1,J2=invmat(n),matrix(n),matrix(n)
 Jinv=J.inv(); G=Jinv*J1; Gp=Jinv*J2-G*G
 C2=J2*J.T+2*J1*J1.T+J*J2.T
 H=Jinv*C2*Jinv.T
 eq(H,Gp+Gp.T+G*G+2*G*G.T+G.T*G.T,'true_C_Hessian_jets')
 K=(G-G.T)/2;Kp=(Gp-Gp.T)/2;S=(G+G.T)/2;Sp=(Gp+Gp.T)/2
 v,v1,v2=(sp.Matrix([rat() for _ in range(n)]) for _ in range(3))
 # Operators a=P+G, a*= -P+G*, D=P+K explicitly tested on 2-jets.
 a2=v2+2*G*v1+(Gp+G*G)*v
 ast2=v2-2*G.T*v1+(-Gp.T+G.T*G.T)*v
 d2=v2+2*K*v1+(Kp+K*K)*v
 ds=(Sp+K*S-S*K)*v
 eq(2*(a2+ast2)-H*v,4*d2-2*ds,'combined_relative_electric')
 # Check the genuine H composition factoring first derivative exactly.
 aaS=(Gp+Gp.T)*v+(G+G.T)*v1+G*(G+G.T)*v
 SaS=(G+G.T)*(-v1+G.T*v)
 eq(H*v,aaS+SaS,'ordered_hessian_composition')

# Fixed positive finite transfer placement with noncommuting J,K.
for trial in range(24):
 k=sp.diag(1,1,3,3);K=k*k;J=invmat(4);C=J*J.T
 Y=J.T*k;X=Y.T*Y;T=Y*Y.T;Jinv=J.inv()
 A=sp.diag(rat(),rat(),rat(),rat());C1=matrix(4);C1=(C1+C1.T)/2
 a=Jinv*A*J;h=Jinv*C1*Jinv.T
 eq(A*X+X*A,Y.T*(a+a.T)*Y,'actual_antibridge_finite')
 eq((A*X+X*A)/2+k*C1*k,Y.T*(h+(a+a.T)/2)*Y,'normalized_site_tangent_finite')
 u=rat();v=rat();P=sp.Matrix([[0,u,0,0],[-u,0,0,0],[0,0,0,v],[0,0,-v,0]])
 assert P*K==K*P
 ap=Jinv*P*J; D=(ap-ap.T)/2;S=(ap+ap.T)/2
 eq(T*ap,-ap.T*T,'metric_native_sign')
 eq(D*T-T*D,T*S+S*T,'metric_connection_commutator')
 I=sp.eye(4)
 for lam in [Q(1,137),Q(1),Q(127)]:
  g=lam*(T+lam*I).inv()
  eq(D*g-g*D,-((I-g)*S*g+g*S*(I-g)),'uniform_resolvent_commutator')
  for ell in [1,2,3,4]:
   z=(I-g)*g**ell
   dg=D*g-g*D
   rhs=-dg*g**ell+(I-g)*sum((g**s*dg*g**(ell-1-s) for s in range(ell)),sp.zeros(4))
   eq(D*z-z*D,rhs,'resolvent_poly_derivative')
 # True double anticommutator from same midpoint transfer and actual
 # coefficient-only Hessian, with no missing sandwich term.
 comm=P*X-X*P;H=P*comm-comm*P
 eq(2*(P*P*X+X*P*P)-H,P*P*X+X*P*P+2*P*X*P,'midpoint_double_anticommutator')
 eq(Y.T*ap*ap.T*Y,-P*X*P,'site_middle_factor_gram')

# Fully noncommuting finite spectral fixtures: treat first four labels as
# external, and retain all six internal labels (including two analog charged
# intermediates). They test the algebra; no claim these toy weights are Wilson.
for trial in range(18):
 n=6;lam=[Q(10),Q(9),Q(7),Q(6),Q(2),Q(13)]
 T=sp.diag(*lam);m=matrix(n);D=(m-m.T)/2
 S=sp.Matrix(n,n,lambda j,i:(lam[i]-lam[j])/(lam[i]+lam[j])*D[j,i])
 eq(S,S.T,'physical_metric_symmetry')
 eq(D*T-T*D,T*S+S*T,'full_eigenbasis_metric')
 B=D*D-(D*S-S*D)/2
 w=lambda m,i:2*lam[m]/(lam[i]+lam[m])
 Z=sp.Matrix(n,4,lambda m,i:sp.sqrt(w(m,i))*D[m,i])
 G=Z.T*Z
 count_extra=0
 for i,j in product(range(4),repeat=2):
  ari=sum((w(m,i)+w(m,j))/2*D[m,i]*D[m,j] for m in range(n))
  eq(B[j,i],-ari,'ordered_arithmetic_full_internal')
  err=sum((sp.sqrt(w(m,i))-sp.sqrt(w(m,j)))**2/2*D[m,i]*D[m,j] for m in range(n))
  eq(ari-G[j,i],err,'exact_geometric_error')
  omitted=sum((w(m,i)+w(m,j))/2*D[m,i]*D[m,j] for m in range(4,n))
  if omitted:count_extra+=1
 assert count_extra>0
 checks['premature_internal_projection_countercontrol']+=count_extra
 # Matching full X and T eigenbases are used for this algebraic fixture.
 # Recover midpoint P from metric D (no fictitious sector restriction).
 P=sp.Matrix(n,n,lambda m,i:2*sp.sqrt(lam[m]*lam[i])/(lam[m]+lam[i])*D[m,i])
 eq(P,-P.T,'midpoint_matched_skew')
 WW=sp.Matrix(n,4,lambda m,i:-sp.sqrt(lam[m]/lam[i])*P[m,i])
 VV=P[:,:4]
 eq(WW,(S-D)[:,:4],'relative_site_vector')
 for i,j in product(range(4),repeat=2):
  c=(lam[i]+lam[j])/(2*sp.sqrt(lam[i]*lam[j]))
  mid=sum(P[m,i]*P[m,j] for m in range(n))
  side=sum(WW[m,i]*WW[m,j] for m in range(n))
  eq(B[j,i],-(c*mid+side)/2,'two_placement_exact_full_weight')
  eq(B[j,i]+(mid+side)/2,-(c-1)*mid/2,'only_midpoint_halfcell_error')
  if i==j: eq(G[j,i],(mid+side)/2,'geometric_and_split_ties')
 # Finite Gram sign check from exact vector factorization, not sign per entry.
 v=sp.Matrix([rat() for _ in range(4)])
 eq((v.T*G*v)[0],(Z*v).dot(Z*v),'finite_gram_quadratic_factor')
 # Exact truncated variable external delta ℓ² guard. Coarser bound uses
 # δ^2 instead of h^2 and Frobenius upper norm of S; analytic proof sums all ℓ.
 for i in range(4):
  g=sp.diag(*[lam[i]/(lam[i]+t) for t in lam]);I=sp.eye(n)
  polys={ell:D*(I-g)*g**ell*D for ell in range(2,11)}
  e2=Q(0)
  for j in range(4):
   q=lam[j]/lam[i];delta=q-1
   if not Q(1,2)<=q<1:continue
   val=sum((-1)**ell*(1-Q(2*comb(2*ell,ell),4**ell))*delta**(ell-2)*polys[ell][j,i] for ell in range(2,11))
   e2+=val*val;checks['variable_delta_entries']+=1
  e=sp.eye(n)[:,i]
  bound=8*sqnorm(D*D*e)+512*sum(z*z for z in S)*sqnorm(D*e)
  assert e2<=bound
  checks['variable_delta_l2_guard']+=1

# Check the exact scalar binomial remainder on rational-square inputs. No
# floating sqrt equality or numerical tail is used.
for g,v in product([F(1,4),F(1,2),F(3,4),F(5,7)], [F(k,32) for k in range(24,32)]):
 delta=(v*v-1)/g
 if delta < -F(1,2) or delta>=0:continue
 z=delta*g;d=(1-g)*(1-1/v)**2
 for L in [2,3,5,8,12,24]:
  coeff=[F(0)]+[(-1)**ell*(1-F(2*comb(2*ell,ell),4**ell)) for ell in range(1,L+1)]
  assert coeff[:2]==[0,0] and all(abs(c)<=1 for c in coeff)
  s=(1-g)*sum(coeff[ell]*z**ell for ell in range(2,L+1))
  assert abs(d-s)<=(1-g)*abs(z)**(L+1)/(1-abs(z))
  checks['binomial_exact_rational_remainder']+=1

# Normalized four-site real Fourier Parseval for true translate-average
# profile; cos/sin use rational squared normalization explicitly.
for trial in range(40):
 e=[rat() for _ in range(4)]
 h=[(e[i]+e[(i-1)%4])/2 for i in range(4)]
 full=lambda x:(sum(x)/2)**2+((x[0]-x[1]+x[2]-x[3])/2)**2+((x[0]-x[2])**2+(x[1]-x[3])**2)/2
 eq(full(e),sum(x*x for x in e),'paired_real_parseval')
 eq(full(h),sum(x*x for x in h),'translate_averaged_parseval')
 assert full(h)<=full(e)
 checks['translate_average_no_volume_loss']+=1

for h,H,W in product([F(i,32) for i in range(1,17)],[F(i,16) for i in range(1,9)],[F(1,i) for i in range(2,15)]):
 if h>H:continue
 K=W*W/(W*W+h*h)
 assert K*h**5<=H**5 and K*h**5<=W*W*H**3
 checks['active_gram_power_price']+=1

print('PASS',len(pins),'genuine immutable input pins;',dict(checks))
