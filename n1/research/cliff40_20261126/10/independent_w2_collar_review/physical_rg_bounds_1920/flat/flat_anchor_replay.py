"""Exact first-shell ordered floor and simultaneous suppression (source upper C retained)."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json,sys
S=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('compact_ward_root.md')
A=146279772979200; r=Q(1,1016064)
def floor_ordered():
 # z=0,rho=1/3, first shell six x with q=2π in (6,7).
 # e^(7/3)<3^(5/2)<16, e^(q/3)>e^2>4.
 assert 3**5<16**2
 a=Q(1,16)
 U=a/4
 negative_Gprime=3*a/8
 wprime=2*6**2*negative_Gprime*U
 # c2 >=36 U0=18; tau1=24 Σ w' and c1=0 at z=0.
 v=18*24*6*wprime
 assert v>68
 return v
def suppression(k=100,K=Q(1),theta=Q(1,2)):
 # dyadic family of genuine periods 3|N; no finite physical coupling permitted assumption needed.
 N=3*2**k
 logL,logU=Q(k,2)+1,Q(k+2)
 assert K/logL<=1
 g2min=K/logU;g2max=K/logL
 umin=g2min/A;umax=g2max/A
 bmin=(1-theta)*umin
 assert 4/((N-4)**2)<umin
 # e^{-x}<2^{-floor(x)} and N<2^(k+2).
 assert r/umax**2>6*(k+2)
 # Thus eta N^(3/2)<1, eta<1/4. At t=N/3, d_t≥N/4.
 assert N//3-1>=N//4 and umax+Q(1,2592)<1
 pref=72*N**9/(g2min**2*bmin**2)
 # Prefactor <=2^p; avoid materializing long powers.
 p=pref.numerator.bit_length()-pref.denominator.bit_length()+2
 assert pref<=Q(2**p)
 decay=N*bmin/10
 bits=decay.__floor__()-p
 assert bits>200
 # 2^200 > 10^60 done exactly: 2^10>10^3.
 assert 2**10>10**3
 return dict(N=N,theta=str(theta),illustrative_K=str(K),
             logN_bounds=list(map(str,(logL,logU))),prefactor_two_exponent=p,
             negative_decay_base2_exponent_floor=decay.__floor__(),
             normalized_D_upper_over_unknown_source_C_sq='<1e-60')
def main():
 print(json.dumps(dict(source_sha256=sha256(S.read_bytes()).hexdigest(),rho='1/3',
  ordered_full_z0_lower_strict=str(floor_ordered()),comparison=suppression(),
  simultaneous_limit='faster than every inverse power on m>=-theta*g_N^2/A, theta<1',
  status='ORDERED_ANCHOR_NONDEGENERATE_BUT_CANNOT_TRANSFER_ON_THIS_MASS_BAND'),indent=2))
if __name__=='__main__':main()
