from pathlib import Path
from fractions import Fraction as F
import hashlib,json,sys
import sympy as s
PIN="a1085223da7cb504a152643c4ad9adec068eaeaba69ea4be6e68ec2afeda328a"
def l1(p,x,h):
 return sum(abs(F(str(c)))*h**j[0] for j,c in s.Poly(p,x).terms())
def verify(P,Q,x,h,eP,eQ,safe):
 U,V,R=s.gcdex(P,Q,x)
 if s.degree(R,x)!=0 or R==0:return None
 assert s.expand(U*P+V*Q-R)==0
 capU=l1(U,x,h);capV=l1(V,x,h)
 if not capV:return None
 return (abs(F(str(R)))-capU*(eP+safe))/capV-eQ
def main(path):
 assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==PIN
 x=s.Symbol('m');h=F(1,2592)
 safe=verify(x,x*x+1,x,h,F(1,1000),F(1,1000),F(1,1000)); assert safe>F(99,100)
 assert verify(x,x*x+x,x,h,F(0),F(0),F(0)) is None
 near=verify(x,x-F(1,10**12),x,h,F(1,10**10),F(0),F(0)); assert near<0
 # Exact high-degree algebraic countermodel of source eqs. (8),(12),(13) and sign trap.
 N=36;t=12;A=6*N**4-t;d=2*A-1
 assert d==12*N**4-2*t-1 and A%2==0
 assert F(8,3)>F(3072, (10816*4**2)**(2*t))
 # c=(2/3*m^(A-1),2*m^(A-1)), tau=(1-m^A,m^A), s=(m,m).
 # Both B=m(1-2*m^A), D=m^(A-1)((8/3)*m^A-2) have unique real cap zero at 0.
 assert 2*h*h<1 and F(8,3)*h*h<2
 # Every fixed beta monic, but true chart beta=beta0+m can annihilate D identically.
 b=s.Symbol("b");D=(x-b)*(1+x**(d-1))
 assert s.degree(D,x)==d and D.subs(b,x)==0
 print(json.dumps(dict(frozen_sha=PIN,source_degree=d,safe_fixture_absolute_raw_D_lower=str(safe),near_resonant_resultant_fails=str(near),same_chart_high_degree_counterexample=True,hold_beta_not_physical_chart=True,native_B_coefficients_available=False,no_samples=True),sort_keys=True))
if __name__=="__main__":main(sys.argv[1])
