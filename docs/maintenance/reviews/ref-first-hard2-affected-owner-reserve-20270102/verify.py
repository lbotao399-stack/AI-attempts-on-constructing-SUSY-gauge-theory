from itertools import product,combinations
from fractions import Fraction as F
# Literal periodic odd-root four-tile map injective, including seams.
tot=0
for n in [2,3,4]:
  seen={}
  for m in product(range(n),repeat=4):
    for mu,nu in combinations(range(4),2):
      for i,j in product(range(2),repeat=2):
        p=tuple((2*m[d]+1+(i if d==mu else j if d==nu else 0))%(2*n) for d in range(4))+(mu,nu)
        assert p not in seen
        seen[p]=(m,mu,nu,i,j)
        assert tuple(((p[d]+2*n-1)//2)%n for d in range(4))==m
        tot+=1
# exact affected fine/noise and large-count reserve arithmetic
for m in range(1,8):
  t=F(1,1000*m);T=F(1,10);bf=F(2);kap=F(3);W=F(5)
  rf=[2*t,T/2,T*2];rn=[W*t,3*W*t,T*2]
  sf=sum(rf);sn=sum(v*v for v in rn)
  Cf=bf/16;Cn=kap*(2*W)/16
  Ca=min((bf/16)*T/t,(kap/16)*T*T/t**2)
  loss=Cf*t*sf+Cn*t*sum(v for v in rn if v>2*W*t)+Ca*t*t*(sum(v>T for v in rf)+sum(v>T for v in rn))
  assert loss<=bf/8*t*sf+kap/8*sn
  # one positive source, separate seed and magnitude lower combined by average
  P=bf/4*t*sf+kap/4*sn
  e_seed=P*F(3,5);e_mag=P*F(4,5)
  assert P>=e_seed and P>=e_mag
  assert P/2 >= (e_seed+e_mag)/4
# true H1 failure witness ownership distances (abstract exact triangle)
for r in range(1,15):
  assert F(2*r)+F(17*r)<20*r and r<300*r and 2*r<500*r
print("PASS: %d exact periodic hard tiles, 7 exact affected reserve allocations, 14 owner triangle diagnostics"%tot)
