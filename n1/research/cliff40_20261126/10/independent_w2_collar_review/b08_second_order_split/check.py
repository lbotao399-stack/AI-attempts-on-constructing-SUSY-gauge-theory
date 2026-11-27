"""Exact 4x4 link-perturbation Feshbach tests on commuting N2 c=1 AP stratum."""
import argparse,json
from pathlib import Path
from itertools import product
from sympy import I,Matrix,Rational as Q,eye,zeros,simplify
from test_transport_rank import native,qlinks,count
def clean(M):return M.applyfunc(simplify)
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("frozen",type=Path);a=ap.parse_args()
 geometry,shifts=native(a.frozen);g=geometry(2)
 import ward_sample as w
 G=[Matrix([[int(z.real)+I*int(z.imag) for z in r] for r in T]) for T in w.GAMMA]
 G5=G[0]*G[1]*G[2]*G[3];B=G[1]*G[3];E=eye(4)
 assert G5.H==G5 and G5**2==E
 base=qlinks(g[0],True,True);walk,R=shifts(base,g)
 assert count(walk,R)==[0,1,0]  # surviving real section is constant color 1
 # Coupled complement color 0: AP time and twisted spatial1, other spatial periodic.
 signs=[int(R[2*j,0,0,0]*R[2*j,walk[2*j,0],0,0]) for j in range(4)]
 assert signs==[-1,-1,1,1]
 A=[(I,-I) if t==-1 else (1,-1) for t in signs]
 def effect(links):
  K=Q(len(links),32)*E # 1/2*||dR p||²; 1/4 is normalized constant N2 section.
  for lam in product(*A):
   # spin matrices are commuting in position Fourier sector; inverse by Clifford identity.
   ww=4-sum((l+1/l)/2 if l in (I,-I) else l for l in lam)
   ww=simplify(ww)
   sk=sum((G[j]*(l-(1/l if l in (I,-I) else l))/2 for j,l in enumerate(lam)),zeros(4))
   Ginv=clean((ww*E-sk)/(ww*ww+sum(1 for l in lam if l in (I,-I))))
   assert (clean(Ginv*(ww*E+sk))==E)
   M=zeros(4)
   for x,mu in links:
    y=int(walk[2*mu,x])
    assert R[2*mu,x,0,0]==1 and R[2*mu,x,1,1]==1 # both source/target color, no AP or twist on these links
    def mode(q):
     z=Q(1,4)
     for l,p in zip(lam,g[0][q]):z*=l**int(p)
     return z
    M+=(-mode(x).conjugate()*(E-G[mu])+mode(y).conjugate()*(E+G[mu]))/8
   K-=G5*M.H*G5*Ginv*M
  K=clean(K)
  assert clean(K.H*G5-G5*K)==zeros(4)
  assert clean(B*K.conjugate()-K*B)==zeros(4)
  chi=simplify((G5*K).trace()/4);alpha=simplify(K.trace()/4)
  assert chi==0
  F=clean(K-alpha*E)
  disc=simplify((F*F).trace()/4)
  assert clean(F*F-disc*E)==zeros(4) and disc<=0
  return dict(local_links=links,scalar_shift=str(alpha),chirality_split=str(chi),
              discriminant=str(disc),case="nonreal" if disc<0 else "second-order degenerate")
 out=[effect([(0,mu)]) for mu in range(4)]
 out.extend([effect([(0,0),(0,1)]),effect([(0,1),(int(walk[2,0]),2)])])
 print(json.dumps(dict(fixtures=out,scope="Projected physical unit-link tangents around pinned commuting AP reference; exact Clifford 4x4 Fourier blocks only; no native field solve"),indent=2))
if __name__=="__main__":main()

