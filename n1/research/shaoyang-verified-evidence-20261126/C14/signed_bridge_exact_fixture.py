"""Exact acceptance-bridge controls; no physical sign or trajectory input."""
from fractions import Fraction as Q
# Irreducible extremal admitted-mass sign. Coarse bins have fractions 4/5, 1/5.
s,q=Q(3,5),Q(1,5)
m=(s-q)/(1-q)
assert m==Q(1,2) and (1-q)*m+q==s
# A positive kernel can reverse a signed full expectation.
x,y,h,k=Q(4,5),Q(1,5),Q(1),Q(5)
assert x-y==s and h*x-k*y<0
assert (h*x-k*y)/(h*x+k*y)==(h*(1+s)-k*(1-s))/(h*(1+s)+k*(1-s))
# T=diag(4,1), T'=-T^(1/2) ones T^(1/2), O=[[0,1],[1,0]], N=2.
p,q=Q(16,17), Q(1,17)
K=(p-q)/(2*(Q(2)-Q(1,2)))
direct=Q(2*(-2)*(4+1),17) # numerator slope / Tr(T^2), base numerator=0
assert direct == Q(-20,17)==-4*K
assert Q(289800)*(Q(1,2)-Q(3,20))/10**30 == Q(10143,10**29)
print("PASS: sharp coarse admissible sign, positive weight can reverse sign, midpoint transfer, narrow Ward face")
