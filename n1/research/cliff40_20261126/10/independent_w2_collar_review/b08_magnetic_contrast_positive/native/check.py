from fractions import Fraction as F
for m in (F(-1,2592),F(0),F(1,2592),F(1,4000)):
 k=1/(2*(m+4)); x=6+2*m
 assert x>2 and 1-k*(x+2)==0
 assert (x*x-4)>0
 for a in ((1,-1,0),(1,1,-2),(0,0,1)):
  j=next(i for i,c in enumerate(a) if c)
  assert -F(a[j])*k*(x*x-4)/2 !=0
for n in (36,39,48,108):
 t=n//3
 assert F(n,2)-t>=F(1,2)
 assert F(2*(n-6),4)+1==F(n-4,2)
print('PASS exact rotated-pole nonremovability and band exponent check; no native eigenvalues evaluated')
