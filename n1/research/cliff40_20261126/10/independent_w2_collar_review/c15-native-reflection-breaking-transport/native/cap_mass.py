from decimal import Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING
with localcontext() as c:
 c.prec=60
 n=10000
 def term(i):
  a=D(i)/n
  e=(48*(a-1)).exp()
  s=(1-a*a).sqrt()
  return (e.next_minus(), e.next_plus(), max(D(0),s.next_minus()),s.next_plus())
 m=[term(i) for i in range(-n,n+1)]
 c.rounding=ROUND_FLOOR
 lo=sum(m[i+n][0]*m[i+n+1][2] for i in range(9620,9990))
 c.rounding=ROUND_CEILING
 hi=sum(m[i+n+1][1]*max(m[i+n][3],m[i+n+1][3]) for i in range(-n,n))
 c.rounding=ROUND_FLOOR
 q=lo/hi
 assert q>D('.68598')
 for rg in [D('1.07')]:
  p=(q/D('1.13'))**2/(D('1.18')*rg)
  assert p>D('.291')

  print('single bare cap lower',q,'pair actual near first eight',p,'R_G',rg)
