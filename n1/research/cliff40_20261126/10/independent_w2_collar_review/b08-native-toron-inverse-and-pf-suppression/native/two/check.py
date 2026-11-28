from fractions import Fraction as Q
N=36;b=1+Q(1,2592);V=N**4
rwin=((b**N-1)**2+2*b**N*Q(1,2**17))/(b**N+1)**2
z=Q(2,3); S=18*(24*z*(1+z)/(1-z)**3+2*z/(1-z))
assert S==13032 and 2*S*Q(1,2**17)<Q(1,4)
assert Q(1,2)+Q(1,8)+1>Q(3,2) # e^(1/2)>3/2
assert b+Q(1,2**17)<Q(3,2)
critical=rwin+Q(3*19**2,N**2*2**17)
assert critical<Q(1,2**14)
assert Q(2592,2**27)<Q(1,2**15)
assert Q(12*V*2592*16,2**45)<Q(1,16)
# Exact periodic versus AP resultant at rational spectral samples.
def T(n,x):
 a,b=Q(1),x
 for _ in range(n):a,b=b,2*x*b-a
 return a
for r in (b,Q(7,6)):
 x=(r+1/r)/2
 assert -(r**N-1)*(r**-N-1)==2*(T(N,x)-1)
 assert (r**N+1)*(r**-N+1)==2*(T(N,x)+1)
print('noncritical three-index reciprocal bound',S)
print('combined critical temporal-spatial unsquared factor <',float(critical))
print('true two-phase toron Pf ratio <2^-27; cofactor <2^-15; physical cap <2^-14')
