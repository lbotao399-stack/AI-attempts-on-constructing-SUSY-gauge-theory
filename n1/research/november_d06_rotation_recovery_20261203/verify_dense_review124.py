from fractions import Fraction as F
from math import factorial,ceil
from itertools import product
ws=[F(58,10),F(37,10),F(298,100),F(26,10),F(237,100),F(221,100)]
hs=[F(214,1000),F(287,1000),F(345,1000),F(393,1000),F(435,1000),F(473,1000)]
def log_low(x,n=70):
    k=0
    while x>=2:x/=2;k+=1
    def z(y):
        t=(y-1)/(y+1)
        return 2*sum(t**(2*i+1)/F(2*i+1) for i in range(n))
    return z(x)+k*z(F(2))
for d,(w,h) in enumerate(zip(ws,hs),1):
    assert d*((w+w**-1)/2-1)<2
    assert h*log_low(w)>F(3,8)
w=ws[-1]
assert F(3,4)*(w+w**-1)/2<F(999,1000)
# Finite arrays with arbitrary signed order of input labels, witness on actual positive macro spins.
count=0
for floor in (1,2,4,8):
  for budget in (2,3,5,7,11):
    U=max(floor,budget)
    for v in product(range(8),repeat=4):
      xs=[j if j>=floor else 0 for j in v]
      cap=[min(j,U) for j in xs]
      assert (sum(xs)>=budget)==(sum(cap)>=budget)
      if sum(cap)>=budget:
        seq=[j for j in cap if j]
        k=next(i for i in range(1,len(seq)+1) if sum(seq[:i])>=budget)
        assert k<=ceil(F(budget,floor))
      count+=1
assert F(6)*9*F(1,108)==F(1,2)
print(f"PASS: all six exact local-degree thresholds incl dense .473, {count} saturated macro witness fixtures, derivative slack arithmetic")
