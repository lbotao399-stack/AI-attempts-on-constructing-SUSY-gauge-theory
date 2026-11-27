from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
# Decimal sqrt and exp are correctly rounded nearest, enlarge outward by one ulp.
def out_exp(x,upper):
 y=x.exp()
 return y.next_plus() if upper else y.next_minus()
def out_sqrt(x,upper):
 if not x:return D(0)
 y=x.sqrt()
 return y.next_plus() if upper else y.next_minus()
n=4000
with localcontext() as ctx:
 ctx.prec=50;ctx.rounding=ROUND_FLOOR
 den=D(0);delta=D(1)/n
 for i in range(n):
  ql=i*delta;qu=(i+1)*delta
  vl=1-qu*qu;vh=1-ql*ql
  den+=delta*out_sqrt(vl,False)*out_exp(-48*(1-ql)-4*vh,False)
with localcontext() as ctx:
 ctx.prec=50;ctx.rounding=ROUND_CEILING
 g=D('0.31');delta=D(1)/n
 # q<0 section on a single worst v=1 bin; all sectors enough for numerator.
 tail=D(0);num=D(0);masses=[];hs=[]
 for i in range(n-1,-1,-1):
  ql=D(i)/n;qu=D(i+1)/n;v=1-ql*ql
  p=delta*out_sqrt(v,True)*out_exp(-48*(1-qu)+4*v,True)
  den1=(D(1)-(2*g*out_sqrt(v,True)).next_plus()).next_minus()
  f=2*v+4*g*v/den1
  num += (p*p+2*p*tail)*f
  tail+=p
 pn=out_exp(D(-44),True)
 f=2+4*g/(1-2*g)
 num+=(pn*pn+2*pn*tail)*f
 ans=out_exp(D('0.00001'),True)*num/(den*den).next_minus()
 assert ans<D('1.02')
 print('strict native Wilson/Pf expected neutral correction multiplier <',ans)
