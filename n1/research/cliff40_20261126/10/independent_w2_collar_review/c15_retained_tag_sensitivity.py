from fractions import Fraction as Q
m=Q(34295,4782969)
u0,u1=Q(35355,100000),Q(70711,100000)
assert 8*u0*u0<1 and 2*u1*u1>1
def probs(u):
 ell=1-m+m*u
 p=m*u/ell
 return ell,p,-2*p*(1-p)
l0,p0,c0=probs(u0)
l1,p1,c1=probs(u1)
assert 0<p0<p1<Q(1,2) and c1<c0<0
for key,a,b in [('ZL',l0,l1),('posterior',p0,p1),('score_without_Z',-2*p1,-2*p0),('cov',c1,c0)]:
 print(key,str(a),str(b),f'[{float(a):.12f}, {float(b):.12f}]')
w=Q(10,43046721)
a=Q(1,3418801)
assert min(a,w)==w
print('site-summed, retained valid predictor lower ZL:',str(w*u0),float(w*u0))
# The excluded cancellation is signed, even on genuine positive branch masses.
assert (1/2)*(1)+(1/2)*(-1)==0
# Signed cancellation on exactly the same two predictor classes, not a separate toy.
pstar = probs(Q(1, 2))[1]
assert (-pstar) * (1 - m) + (1 - pstar) * (m / 2) == 0
print("same-law signed centered mark cancels exactly at u=1/2")
