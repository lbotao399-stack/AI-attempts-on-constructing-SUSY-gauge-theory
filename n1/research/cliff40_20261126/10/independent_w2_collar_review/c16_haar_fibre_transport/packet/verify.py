from fractions import Fraction as F
n=0
for eps in [F(1,2**k) for k in range(1,21)]:
 a=b=(1-eps)/2
 assert 2*a+eps==1
 for k in range(2,45):
  u=F(1,2**k)
  cos=(1-u*u)/(1+u*u)
  sin=2*u/(1+u*u)
  assert cos*cos+sin*sin==1
  norm=(a+b*cos)**2+(b*sin)**2
  assert norm==((a+b)**2-2*a*b*(1-cos))
  h=u*u
  assert norm-((1-eps-h)**2)==2*(a+b)*h-h*h-2*a*b*(1-cos)
  assert norm>((1-eps-h)**2)
  assert norm<(a+b)**2
  assert u/h==2**k
  n+=1
print(n,'exact rational wall interior / divergent-cutoff quotient tests')
