from fractions import Fraction as F
# Fixed L=3^(100 k), use rational powers in hundredths exactly.
def powL(k,p):
 return F(3)**(k*p)
checks=0
for k in range(1,5):
 # representative finite pre-ratio constants; enlarge L then shrink r,
 # not an estimate of their true physical values.
 C=F(10); Cp=F(10); r=F(1,1000)
 # degree-two forward exponent −3/10−2γ+1/20 = −33/100
 assert C*powL(k,-33)<F(1,2)
 # reverse exponent −19/100+2γ−1/20 = −16/100
 assert powL(k,-16)<1
 # nonlinear 1/20−γ=1/100; choose radius after L if needed.
 rr=min(r,F(1,100)/(Cp*powL(k,1)))
 assert (C*powL(k,-20)+Cp*rr)*powL(k,1)<F(1,2)
 checks+=3
 for t in range(1,12):
  # scalar matching (11): geometric sums and tail at infinity
  w=lambda j:powL(k,-5*(t-1-j))
  common=sum((powL(k,-44*j)*w(j) for j in range(t)),F(0))
  tail=powL(k,-44*t)/(1-powL(k,-44))
  bound=powL(k,-5*(t-1))*(1/(1-powL(k,-39))+1/(1-powL(k,-44)))
  assert common+tail<=bound;checks+=1
  for s in range(t):
   pending=sum((powL(k,400*j)*powL(k,-5*(t-2-j)) for j in range(s)),F(0))
   pbound=powL(k,400*s)*powL(k,-5*(t-1-s))/(powL(k,400)-1)
   assert pending<=pbound;checks+=1
# exact anti-wrapping examples: same unmarked error does not imply measured
# arbitrary cutoff-dependent operator error, shared overlapping draw cannot
# be independently resampled.
for N in range(1,20):
 f=F(1)+F(1,2)**N; ft=F(1); coef=F(2)**N
 assert coef*(f-ft)==1
 checks+=1
shared=sum(x*x for x in (-1,1))/2
independent=sum(x*y for x in (-1,1) for y in (-1,1))/4
assert shared==1 and independent==0;checks+=1
print('PASS',checks,'exact fixed-birth recurrence arithmetic and scope counterexamples')
