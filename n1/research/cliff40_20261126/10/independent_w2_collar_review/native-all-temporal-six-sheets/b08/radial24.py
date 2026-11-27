from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
def exp_bound(x,upper):
 y=x.exp()
 return y.next_plus() if upper else y.next_minus()
def sqrt_bound(x,upper):
 if not x:return D(0)
 y=x.sqrt()
 return y.next_plus() if upper else y.next_minus()
n=10000
hl=D('-.0154'); hu=D('-.0152')
dl=4*hl*(1+hl);du=4*hu*(1+hu)
with localcontext() as c:
 c.prec=50;c.rounding=ROUND_FLOOR
 den=D(0);low=D(0);dx=D(1)/n
 for i in range(n):
  q0=i*dx;q1=(i+1)*dx;vl=1-q1*q1;vh=1-q0*q0
  d=1+dl*vh
  den+=dx*sqrt_bound(vl,False)*exp_bound(-48*(1-q0),False)*d*d
  low+=dx*sqrt_bound(vl,False)*exp_bound(-48*(1-q0),False)*D(4)/3*(1+2*hl)*vl*d
with localcontext() as c:
 c.prec=50;c.rounding=ROUND_CEILING
 num=exp_bound(D(-48),True)*2;gen=exp_bound(D(-48),True)*3; ev=exp_bound(D(-48),True)
 dx=D(1)/n;dupp=exp_bound(D(-48),True)
 for i in range(n):
  q0=i*dx;q1=(i+1)*dx;v=1-q0*q0
  # Pf_free^2 factor is d(v)^2≤1. Use exact product with neutral C, one d cancels.
  w=dx*sqrt_bound(v,True)*exp_bound(-48*(1-q1),True)
  dhi=1+du*(1-q1*q1)
  dupp+=w*dhi*dhi
  num+=w*D(4)/3*(1+2*hu)*v*dhi
  gen+=w*2*sqrt_bound(v,True)*dhi*sqrt_bound(dhi,True)
  ev+=w*dhi*dhi*v
 b=num/den;g=gen/den
 assert b<D('.07917') and g<D('.46') and ev/den<D('.061')
 print('exact free relative Pf radial upper neutral/overall',b,g,ev/den)

with localcontext() as c:
 c.prec=50;c.rounding=ROUND_FLOOR
 l=low/dupp
 assert l>D('.07760')
 print('exact free radial neutral lower',l)
