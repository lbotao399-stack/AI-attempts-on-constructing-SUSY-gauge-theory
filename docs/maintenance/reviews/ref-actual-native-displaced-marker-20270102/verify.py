from fractions import Fraction as F
n=0
for L in range(3,24,2):
 for d in range(101):
  assert max(F(d,L)+1-3,0)<=F(max(d-3,0),L)
  for diam in range(15):
   for pip in range(8):
    assert max(F(d+diam,L)+2+pip-3,0)<=F(max(d-3,0)+diam,L)+pip
    n+=1
print("PASS shifted parent/wing displacement inequalities",n)
