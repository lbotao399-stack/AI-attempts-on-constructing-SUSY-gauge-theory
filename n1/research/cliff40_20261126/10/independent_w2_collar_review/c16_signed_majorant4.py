from fractions import Fraction as Q
from math import prod
import runpy
ns=runpy.run_path("c16_signed_quotient4.py")
d,n,r=(ns[k] for k in ("d","n","r"))
rad=(Q(1,16),Q(1,16),Q(1,8),Q(1,8))
def num(m):return bin(m).count("1")
def w(m):return prod(rad[i] for i in range(4) if m>>i&1)
def byorder(jet,k):
 return sum(abs(x)*w(m)/abs(d[0]) for m,x in jet.items() if num(m)==k)
eta=[Q(0)]+[byorder(d,k) for k in range(1,5)]
nu=[byorder(n,k) for k in range(5)]
gain=[Q(1)]
for k in range(1,5):
 gain.append(sum(eta[i]*gain[k-i] for i in range(1,k+1)))
envelope=sum(nu[i]*gain[4-i] for i in range(5))
exact=abs(r[15])*w(15)
assert exact<=envelope
scale=Q(1,4)
rescaled=sum(eta[i]*scale**i for i in range(1,5))
assert rescaled<Q(1,2)
print("eta by order",eta,"eta total",sum(eta),"eta quarter-radii",rescaled)
print("gain vector",gain,"fourth exact",exact,"bound",envelope)
