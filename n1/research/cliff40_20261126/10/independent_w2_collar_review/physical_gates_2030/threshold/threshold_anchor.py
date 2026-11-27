"""Exact normalized transverse residual certificate; synthetic arithmetic only."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json,sys
def anchor(Wlo,Ahi,blo,chi,lam=None):
 W,A,b,c=map(Q,(Wlo,Ahi,blo,chi))
 if W<=0 or A<1 or b<=0 or c<0:return None
 if lam is None:
  if A>1:lam=b/(A-1)
  else:lam=(c+1)/(2*b)
 lam=Q(lam)
 if lam<=0:raise ValueError('positive directed lambda only')
 U=A*lam**2-2*b*lam+c
 if U<0:raise ValueError('inconsistent commutator upper')
 if U>=lam**2:return None
 return dict(lambda_=lam,scaled_residual_upper=U,D_positive_lower=W*(lam**2-U)/(2*lam))
def chart_width(N,beta,m,bphys,rB=Q(0)):
 # For |beta-beta0|<=rB take actual u(beta)=4/(A_loc beta).
 A=146279772979200
 r_m=(1+m)/(768*N**4)
 if rB>=beta:raise ValueError('outside positive beta')
 loss=4*rB/(A*beta*(beta-rB))
 return max(Q(0),N*(r_m-loss))
def main():
 src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('full_electric_wronskian_control.md')
 assert sha256(src.read_bytes()).hexdigest()=='d2675396204dd1fd382b820fc09691776aa7c02344f1dd0ff1622749f9e3c56b'
 # Valid strict Cauchy margin test: Gram PSD, A>=1.
 A,b,c=Q(2),Q(3,2),Q(2)
 assert A*c>b*b>(A-1)*c
 ok=anchor(1,A,b,c);assert ok['lambda_']==Q(3,2) and ok['D_positive_lower']==Q(1,12)
 assert anchor(1,2,1,2) is None  # positive vacuum/full W/electric trace only insufficient
 assert anchor(1,2,Q(3,2),Q(9,4)) is None  # equality not accepted
 assert anchor(1,1,1,2)['D_positive_lower']==Q(1,3)
 assert anchor(0,2,Q(3,2),2) is None
 N=36;beta=Q(4);x=Q(1,1000000)
 m=x/N-Q(4,146279772979200)/beta
 assert abs(m)<Q(1,2592)
 width=chart_width(N,beta,m,beta)
 assert Q(1,10**8)<width<Q(3,10**8)
 print(json.dumps(dict(frozen_source='441e3e58991506885146b25f1708432528c0c093',
 strict_correlated_control={k:str(v) for k,v in ok.items()},
 lessequal_correlation_reject=True,zero_W_reject=True,
 chart_example=dict(N=36,beta=4,explicit_x_center=str(x),fixed_beta_x_radius=str(width)),
 actual_physical_compound_traces=None,
 status='EXACT_CONDITIONAL_THRESHOLD_ANCHOR; ORIGINAL TUNING COVER UNRESOLVED'),indent=2))
if __name__=='__main__':main()
