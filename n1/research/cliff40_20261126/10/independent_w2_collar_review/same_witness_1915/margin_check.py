"""Exact constants for a conditional B08.2.2 original tuning tube."""
from fractions import Fraction as Q
import json
def const(N,beta,m):
 assert N>=36 and N%3==0 and beta>=4 and abs(m)<=Q(1,2592)
 b=beta+6/(N*(1+m))+12*N**3*max(0,-m)/(1+m)
 M=(2**29)*N**5*(b/beta)**2
 r=(1+m)/(768*N**4); s=beta/(16384*N**4*b)
 return M,r,s
def tubes(M,r,s,d,a,h,k):
 """d=certified |D(center)| lower; a=certified sum of four absolute marks upper.
 h,k are the directed max displacements on the SAME rectangle.
 """
 t=max(h/r,k/s)
 if not 0<=t<1: raise ValueError('outside original polydisk')
 e=M*t/(1-t)
 lip=max(d-a*e-2*e**2,Q(0))
 A=d/(2*M*M)
 schwarz=2*M*M*(A-t)/(1-A*t) if A>t else 0
 return max(lip,schwarz)
def main():
 M,r,s=const(36,Q(4),Q(0))
 M0=M/64
 assert M0>0 and M>10**16
 illustrative=Q('1e-6'); q0=illustrative/(2*M*M)
 # Sufficient for half of initial anchor with a sharper known center cap.
 tn=illustrative/(16*M*M0)
 positive=tubes(M,r,s,illustrative,4*M0,r*tn,s*tn)
 assert positive>illustrative/2
 assert tubes(M,r,s,illustrative,4*M0,r/4,s/4)==0
 # Without the center anchor, even exact derivatives and positivity of a
 # comparator do not set scale. Show arbitrarily tiny positive determinants
 # while all magnitudes, jets, and an upper Wronskian-type product are obeyed.
 for e in map(Q,('1e-6','1e-30','1e-100')):
  c=(Q(0),Q(1));T=(-e,Q(0))
  D=c[0]*T[1]-c[1]*T[0]
  assert c[1]>0 and D==e and D*D<1
 print(json.dumps(dict(math_fixture='N=36 beta=4 m=0, not an allowed simultaneous family witness',
 M=float(M),radius_m=float(r),radius_beta=float(s),
 quarter_disk_upper_error_using_mass_center_cap=float(4*M0*(M/3)+2*(M/3)**2),
 illustrative_anchor=str(illustrative),schwarz_normalized_threshold=float(q0),
 sufficient_half_anchor_m_displacement=float(r*tn),
 sufficient_half_anchor_beta_displacement=float(s*tn),finite_controls=True,
 physical_anchor=None,verdict='UNRESOLVED_B08.2.2, no same-law normalized absolute anchor tied to actual tuning domain'),indent=2))
if __name__=='__main__':main()
