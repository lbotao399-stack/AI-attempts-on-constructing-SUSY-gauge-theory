"""Exact concrete mask/fit identities and full post-reset owner check only."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from check_resolved_emission import mul, scale, unit, val, prod as bankprod
cases=0
X={0};Y={0,1};Z={0}
for bits in product(range(2),repeat=4):
    bad={i for i,b in enumerate(bits) if b}
    cx=int(not bad&X);cy=int(not bad&Y);cz=int(not bad&Z)
    for f,c,h,p,d,e,t in product((-2,0,3),repeat=7):
      assert cx*f==cy*f+(cx-cy)*f
      assert cx*t-cy*t-(cx-cy)*t==0
      assert cx*f==c+cx*(f-c)-(1-cx)*c
      assert cx*(f-c)==cy*(f-c-h)+cy*h+(cx-cy)*(f-c)
      assert cy*h==cz*h-(cz-cy)*h
      assert -d*p==-d*cx*p-d*(p-cx*p)
      assert e*p==e*cy*p+e*(p-cy*p)
      # actual action plus globally compensated exponent, arbitrary prices
      beta=13
      assert -beta*p==-(beta-d+e)*p-d*p+e*p
      assert sum(int(bad&Y==D) for D in ({1},))==cx-cy
      cases+=1
N=0
for bits in product(range(2),repeat=4):
  bad={i for i,b in enumerate(bits) if b}
  # exact covering old Kpre family: one complete flagged owner per bad site
  old=[({i},{i},unit if i%2 else val(i,i,2)) for i in sorted(bad)]
  H=[({0,1},unit),({2,3},val(3,3,-7)),({1,2},unit),({0,2},val(5,5,11))]
  H=[(Y,bad&Y,v) for Y,v in H if bad&Y] # only true hit branches
  for ms in product(range(3),repeat=len(H)):
    occ=[(Y,D,v,('K',i)) for i,(Y,D,v) in enumerate(old)]
    occ += [(Y,D,v,('H',i)) for i,((Y,D,v),m) in enumerate(zip(H,ms)) for _ in range(m)]
    whole=scale(bankprod(v for _,_,v,_ in occ),F(1,prod(factorial(m) for m in ms)))
    seen=set();values=[];U=set()
    for i in range(len(occ)):
      if i in seen:continue
      Q={i}
      while True:
        T=Q|{j for j in range(len(occ)) if any(occ[j][0]&occ[k][0] for k in Q)}
        if T==Q:break
        Q=T
      seen|=Q
      X=set().union(*(occ[j][0] for j in Q))
      D=set().union(*(occ[j][1] for j in Q if occ[j][3][0]=='K'))
      assert D and D==bad&X and not X&U
      U|=X
      counts=[sum(occ[j][3]==('H',k) for j in Q) for k in range(len(H))]
      assert all(v in (0,ms[k]) for k,v in enumerate(counts))
      values.append(scale(bankprod(occ[j][2] for j in sorted(Q)),F(1,prod(factorial(m) for m in counts))))
    assert whole==bankprod(values)
    assert bad<=U
    N+=1
print(f'PASS: {cases} exact short-mask/scalar/coupling identities; {N} post-reset owner and coverage identities')
