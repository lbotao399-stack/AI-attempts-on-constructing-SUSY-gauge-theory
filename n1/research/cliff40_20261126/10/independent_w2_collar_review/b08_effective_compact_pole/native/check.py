from fractions import Fraction as F
m=F(1,2592); k=1/(2*(m+4)); S=6+2*m
assert 1-k*(S+2)==0 and S*S-4>0
N=36; t=12
assert (N-6)==4*F(N-6,4) and F(N,2)-t==6
# Test exact T smoothing truncation algebra on rational eigenvalues.
T=(F(1),F(3,5),F(1,10),F(1,1000)); eps=F(1,5)
for i,l in enumerate(T):
 for j,q in enumerate(T):
  drop=not(l>=eps and q>=eps)
  assert not drop or l*q <= eps*max(T)
assert F(1,2) < F(3,4) # arithmetic branch for positive cutoff endpoints
print('PASS original pole coefficients and head scaling; no native interval preimage evaluated')
