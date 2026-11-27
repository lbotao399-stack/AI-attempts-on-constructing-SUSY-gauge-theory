from geometry import *
from fractions import Fraction as F
import json
def inverse(w):return tuple((x,i,-s) for x,i,s in w[::-1])
def red(w):
 out=[]
 for e in w:
  if out and out[-1][:2]==e[:2] and out[-1][2]==-e[2]:out.pop()
  else:out.append(e)
 return tuple(out)
def refl(x,i):
 y=list(x);y[i]=(1-y[i])%N;return tuple(y)
def reflword(w,i):
 return tuple((shift(refl(x,i),i,-1),j,-s) if i==j else (refl(x,i),j,s) for x,j,s in w)
def through(w):return red([(o,0,-1),*w,(o,0,1)])
left={tuple(w) for w in clover(o) if all(x[0] in (0,1) for x,j,s in w)}
assert len(left)==2
for w in left:
 assert reflword(w,0)==inverse(through(w)), (w,reflword(w,0),inverse(through(w)))
def shiftword(w,x):return tuple((shift(q,0,x),i,s) for q,i,s in w)
west={red([(shift(o,0,-1),0,-1),*shiftword(w,-1),(shift(o,0,-1),0,1)]) for w in left}
assert len(west)==2
assert west|left==set(map(tuple,clover(o)))
east={red([(o,0,1),*shiftword(w,1),(o,0,-1)]) for w in left}
F1={red([(o,0,1),*w,(o,0,-1)]) for w in clover(shift(o,0))}
assert F1==left|east
# Check path factorization and all r-spaced correlation terms are disjoint slabs.
lines=lambda j:tuple((shift(o,0,i),0,1) for i in range(j))
for i in range(0,18,2):
 for j in range(i+2,18,2):
  p=red([*inverse(lines(i)),*lines(j)])
  assert p==lines(j)[i:]
  sl=lambda j:(j,(j+1)%N)
  assert set(sl(i)).isdisjoint(sl(j))
eta=F(1,1259712)
B_coeff=F(171,16)+3*eta
Chi=F('1.20817208204')
v=(3-Chi)/4
upper=B_coeff*v
# The exact pinned two-state ratio d1/d0=(4/9)rK B; window requires B>4.94485.
assert upper<F('4.788') and upper<F('4.94485046')
print(json.dumps(dict(native_N=N,nonwrapping_even_column_centers=list(range(0,18,2)),orientation_exact=True,native_chi2_lower=float(Chi),B_coeff=float(B_coeff),true_B_upper=float(upper),compression_window_lower_B=4.94485046,window_excluded_for_two_state_trial=True,full_thermal_excluded=False),indent=2))
from math import factorial
def ib(n,J=64):
 term=lambda j:F(4**(2*j+n),factorial(j)*factorial(j+n))
 z=sum(term(k) for k in range(J+1))
 return z,z+term(J+1)/(1-F(16,(J+2)*(J+2+n)))
R=(ib(2)[1]/ib(1)[0])**4
ratio=F(4,9)*R*upper
assert ratio<F('.959')<F('.99')
print(json.dumps({"verified_compressed_d1_d0_upper":float(ratio),"rejection_excludes_full_thermal":False},indent=2))
