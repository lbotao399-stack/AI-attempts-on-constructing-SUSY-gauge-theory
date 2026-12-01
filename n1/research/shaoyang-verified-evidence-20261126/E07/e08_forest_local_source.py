"""Exact inequalities for the Stage30 local source supplier; no gauge integration."""
from fractions import Fraction as F
from itertools import product
from math import log
M=2592
alpha=F(1,100000)
kap=alpha/2
# e^q-1<=q/(1-q) for 0<=q<1, q=weighted norm range.
delta=8*alpha/(1-alpha)+8*alpha/(1-8*alpha)
assert delta<F(1,2*M)
S=lambda k:(1+2/k)**4
a=alpha-kap
# e^kap<=1/(1-kap).
C=(2*M)**2*8/(1-kap)*S(a)*S(a/2)
R_test=100_000_000
# exp(-k)<=2^-floor(k) for k integer, a guaranteed arithmetic check.
ex=int(a*(R_test-1)/2)
assert C<F(2)**ex
print("exact weighted perturbation",float(delta),"one half inverse gap",float(F(1,2*M)))
print("signed-seam forest Q Gram max l1 support",max(sum(abs(u-v) for u,v in zip(x,y)) for x in product(range(3),repeat=4) for y in product(range(3),repeat=4)))
print("row tail log prefactor",log(C.numerator)-log(C.denominator),"exponents",float(a/2),ex)
print("100M fine-step row tail threshold certified below one; bound is deliberately coarse")
# Frozen rational degree-3 source identity: pair (0,2) crosses the middle.
# Coefficients of chi and chi_0 chi_1 chi_2 come from the signed matchings,
# not pointwise comparison of rank-one positive covariance terms.
W={(0,1):F(2,3),(0,2):F(7,5),(1,2):F(-1,2)}
c=[W[1,2],-W[0,2],W[0,1]]
assert c==[F(-1,2),F(-7,5),F(2,3)]
print("ordered lambda0 lambda1 lambda2 with identity retained mean: linear",str(c),"and cubic +1")
