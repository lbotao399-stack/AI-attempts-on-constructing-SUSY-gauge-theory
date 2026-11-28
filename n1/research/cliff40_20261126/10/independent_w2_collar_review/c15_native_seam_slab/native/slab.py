import decimal as d
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod

def ex(a,n=66):
    term=sm=F(1)
    for k in range(1,n+1):
        term*=a/k;sm+=term
    return sm,sm+term*a/(n+1)/(1-a/(n+2))

pts=list(product(range(6),repeat=2))
def sb(s,i):return 1 if s>>i&1 else -1
def calc(mode,transpose,defect):
  with d.localcontext() as ctx:
    ctx.prec=35
    ctx.rounding=d.ROUND_FLOOR if mode==0 else d.ROUND_CEILING
    def expm(k):
      a,b=ex(F(abs(k)*8,5),350)
      if k<0:a,b=1/b,1/a
      x=(a,b)[mode]
      return d.Decimal(x.numerator)/d.Decimal(x.denominator)
    exps={k:expm(k) for k in [0,3,5,-3,-5,10,-10,20,30,-20,-30]}
    def co(k):return (exps[k]+exps[-k])/2
    def pot(x,y,v):
      # In-plane white with two positive exterior black neighbors;
      # in-plane black with two adjacent exterior whites, each five
      # other black neighbors are fixed positive.
      return exps[10*v] if (x+y)%2==0 else co(25+5*v)**2
    def ww(x,y,axis):
      xp,yp,ax=(y,x,1-axis) if transpose else (x,y,axis)
      return 3 if defect and (xp,yp,ax)==(1,0,0) else 5
    row=[]
    for y in range(6):
      row.append([prod(pot(x,y,sb(s,x))*exps[ww(x,y,0)*sb(s,x)*sb(s,(x+1)%6)]
                       for x in range(6)) for s in range(64)])
    def apply(v,y):
      for x in range(6):
        b=1<<x;j=ww(x,y,1);a,c=exps[j],exps[-j]
        for s in range(64):
          if s&b:continue
          p,q=v[s],v[s|b]
          v[s],v[s|b]=a*p+c*q,c*p+a*q
      return v
    z=d.Decimal(0)
    for s in range(64):
      v=[d.Decimal(0)]*64;v[s]=row[0][s]
      for y in range(5):
        v=apply(v,y)
        v=[v[i]*row[y+1][i] for i in range(64)]
      z+=apply(v,5)[s]
    return z

def bounds(sw,defect):return tuple(calc(j,sw,defect) for j in (0,1))
R=[bounds(sw,k) for k in (False,True) for sw in (False,True)]
for at in (0,2):
  assert max(R[at][0],R[at+1][0])<=min(R[at][1],R[at+1][1])
lo=F(max(R[2][0],R[3][0]))/F(min(R[0][1],R[1][1]))
hi=F(min(R[2][1],R[3][1]))/F(max(R[0][0],R[1][0]))
assert F(4076,100000)<lo<=hi<F(4077,100000)
print('positive transfer 64 live states per start, periodic 36 spins; 18 incumbent black signs eliminated')
print('row/column exact-interval overlap at both actual fields')
print('ratio 0.04076 < defect/flat < 0.04077; finite directed flat/defect conditional comparison')

