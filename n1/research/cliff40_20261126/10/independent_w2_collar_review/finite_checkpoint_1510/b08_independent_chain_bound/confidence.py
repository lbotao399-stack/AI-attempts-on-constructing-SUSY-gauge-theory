"""Deterministic postprocessor for non-asymptotic independent-chain block envelopes."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal
T=14_120_000_000
def q(x):
 if isinstance(x,float) or isinstance(x,bool): raise TypeError("use exact rationals/Decimal, not float/bool")
 return F(x)
def root_upper(f,bits=48):
 a=f.numerator; b=f.denominator; unit=1<<bits
 k=isqrt((a*unit*unit)//b)
 return F(k if k*k*b==a*unit*unit else k+1,unit)
def ceil_log2(z):
 k=0
 while (1<<k)<z:k+=1
 return k
def interval(means,cap,claims,alpha,bias=None,arith=0):
 """One coordinate, uniform chain-level normalized stats (independent trajectories only).
 Decimal inputs represent finite logged values; arith must bound its estimation error.
 bias bounds mean transient, truncation if targeting unclipped, and numerical-law errors.
 """
 x=[q(i) for i in means]; n=len(x); C=q(cap); a=q(alpha); ar=q(arith)
 if n<1 or C<=0 or not (0<a<1) or type(claims) is not int or claims<1 or ar<0 or any(abs(i)>C for i in x): raise ValueError("invalid parameter")
 k=ceil_log2(F(2*claims,1)/a)
 radius=C*root_upper(F(2*k,n)); average=sum(x,F(0))/n
 finite=[max(-C,average-radius-ar),min(C,average+radius+ar)]
 out=dict(chain_average=average,sampling_radius=radius,finite_initialized_expectation=finite,stationary=None,bound_scope="independent_chain_means_only",n=n)
 if bias is not None:
  b=q(bias)
  if b<0: raise ValueError("negative bias")
  # No clipping at C here: target may be the original unbounded mean.
  out["stationary"]=[finite[0]-b,finite[1]+b]
 return out
def normalized(A,Z):
 """Certified interval for a/z; z must have positive lower bound."""
 a,b=map(q,A); z,w=map(q,Z)
 if a>b or z>w or z<=0: raise ValueError("denominator unresolved")
 aa=[v/u for v in (a,b) for u in (z,w)]; return min(aa),max(aa)
def sample_floor(cap,halfwidth,claims,alpha):
 C=q(cap); e=q(halfwidth); a=q(alpha)
 if C<=0 or e<=0 or not 0<a<1 or type(claims) is not int or claims<1: raise ValueError("invalid design")
 # Minimal n for this use of the conservative ceil-log2 Hoeffding guarantee; not a lower bound on all methods.
 t=2*ceil_log2(F(2*claims,1)/a)*(C/e)**2
 return (t.numerator+t.denominator-1)//t.denominator
if __name__=="__main__":
 import json
 n=8; J=3*37; alpha=F(1,20)
 o=interval([0]*n,T,J,alpha)
 print(json.dumps(dict(clip=T,per_mass_independent_trajectories=n,total_claims=J,alpha=str(alpha),
    worst_case_coordinate_radius=str(o["sampling_radius"]),radius_over_range=float(o["sampling_radius"]/T),
    sufficient_n_for_abs_error_1e_4=sample_floor(T,F(1,10_000),J,alpha),
    stationary=False),sort_keys=True))
