"""Exact second-order Feshbach tie-break check for a physical N2 family; no solve."""
import argparse,json
from pathlib import Path
from sympy import I,Matrix,eye,zeros,sqrt,simplify,diag
from test_transport_rank import native

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('frozen',type=Path);a=p.parse_args()
 native(a.frozen)
 import ward_sample as ward
 G=[Matrix([[int(z.real)+I*int(z.imag) for z in row] for row in x]) for x in ward.GAMMA]
 for i in range(4):
  for j in range(4):assert G[i]*G[j]+G[j]*G[i]==(2*eye(4) if i==j else zeros(4))
 # Active original corank-eight subspace: one four-spin gamma block per lambda1.
 # lambdas 2,3 both +1. Color-0 temporal inverse from (aI-Q)/2, Q²=0.
 a=sqrt(2);T=G[1]*G[0]*G[2];E=eye(4)
 assert T*T==-E and T.H==-T and T.trace()==0
 out=[]
 for ell in (-1,1):
  p0=(1+ell/a)/2;p1=(1-ell/a)/2;p01=1/(2*a)
  assert simplify(p0*p1-p01*p01)==0
  X=ell*G[1];Y=G[2]
  inv00=(a+ell)*E/2;inv11=(a-ell)*E/2;inv01=-G[0]/2;inv10=G[0]/2
  P2=(ell*p0+p1)/2
  F=P2*E+p0*X*inv00*X+p1*Y*inv11*Y+p01*(X*inv01*Y+Y*inv10*X)
  scalar=simplify(F.trace()/4);other=(F-scalar*E).applyfunc(simplify)
  assert other==(-ell*p01*T).applyfunc(simplify)
  assert (other*other).applyfunc(simplify)==-E/8
  out.append(dict(lambda1=ell,scalar=str(scalar),imaginary_pair_exact="±i*sqrt(2)/4",
              multiplicity_each=2,real_local_mass_tie_break=False))
 print(json.dumps(dict(first_order_link_compression="identically zero for any physical SU2 tangent",
       reference_mass="-2+sqrt(2)",second_order=out,scope="exact Clifford blocks and analytic local negative result on one noncommuting perturbation; no field solve"),indent=2))
if __name__=='__main__':main()

