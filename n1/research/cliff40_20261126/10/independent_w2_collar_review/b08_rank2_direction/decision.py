"""Exact rational controls for same-field shifted inertia and rank-two proof."""
from fractions import Fraction as Q

def q(x):
 if type(x) not in (int,str,Q):raise ValueError("exact rational required")
 return Q(x)

def pf_sign(index,baseline=3888):
 if type(index) is not int or type(baseline) is not int or (index-baseline)%2:
  raise ValueError("unpaired shifted inertia")
 return 1 if (((index-baseline)//2)%2)==0 else -1

def inertia_gate(index,shift,rho,linv_norm,pivot_floor):
 """A declared shifted LDL certificate only; no native factor or proof trust."""
 shift,rho,l,d=map(q,(shift,rho,linv_norm,pivot_floor))
 if rho<0 or l<=0 or d<=0:raise ValueError("invalid norm budget")
 pf_sign(index)
 return l*l*rho<d

def center_status(minus,plus,delta,baseline=3888):
 """Each shifted input (shifted inertia, certified_bool), explicit no-guess."""
 d=q(delta)
 if d<=0:raise ValueError("shift delta must be positive")
 n1,ok1=minus;n2,ok2=plus
 if type(ok1) is not bool or type(ok2) is not bool:raise ValueError("expected certified statuses")
 if not(ok1 and ok2) or n1!=n2:return None
 return (pf_sign(n1,baseline),d)

def bracket_step(left,right,samples):
 """Left/right certificates carry (exact bare m, orientation ±1).
    Samples without certified sign are represented by None and never update."""
 L,sl=left;R,sr=right;L,R=q(L),q(R)
 if not L<R or sl not in (-1,1) or sr!=-sl:raise ValueError("inconsistent starting bracket")
 pts={L:sl,R:sr}
 for t,s in samples:
  t=q(t)
  if not L<t<R:raise ValueError("probe outside bracket")
  if s is None:continue
  if s not in (-1,1) or t in pts and pts[t]!=s:raise ValueError("contradictory certified sign")
  pts[t]=s
 allp=sorted(pts)
 choices=[(b-a,a,b,pts[a],pts[b]) for a,b in zip(allp,allp[1:]) if pts[a]!=pts[b]]
 _,a,b,sa,sb=min(choices)
 return {"left":(a,sa),"right":(b,sb),"shrunk":b-a<R-L}

def rank2_gate(*,half_width,complement_center_gap,complement_derivative,
       offdiag_upper,offdiag_derivative,half_trace_derivative_interval,left,right):
 """Scalar Kramers block premises; independently checked orientation/J not inferred here."""
 w,c0,cd,b,bd=map(q,(half_width,complement_center_gap,complement_derivative,offdiag_upper,offdiag_derivative))
 lo,hi=map(q,half_trace_derivative_interval)
 l0,l1=map(q,left);r0,r1=map(q,right)
 if w<=0 or c0<=0 or min(cd,b,bd)<0 or lo>hi or l0>l1 or r0>r1:raise ValueError("inconsistent bounds")
 C=c0-w*cd
 if C<=0:return {"status":"unresolved_complement_gap","complement_gap":C}
 padding=2*bd*b/C+b*b*cd/(C*C)
 deriv=(lo-padding,hi+padding)
 increasing=deriv[0]>0
 decreasing=deriv[1]<0
 if not increasing and not decreasing:
  return {"status":"unresolved_scalar_derivative","complement_gap":C,"derivative":deriv}
 if not ((increasing and l1<0<r0) or (decreasing and r1<0<l0)):
  return {"status":"unresolved_scalar_endpoint_signs","complement_gap":C,"derivative":deriv}
 return {"status":"conditional_unique_exact_corank2","complement_gap":C,"derivative":deriv}

