from fractions import Fraction as F
def row(a):return (a,1-a)
v=(F(5,4),F(-1,4))
n=0
for p in range(1,20):
 for q in range(1,20):
  k=(row(F(p,20)),row(F(q,20)))
  z=tuple(sum(v[i]*k[i][j] for i in range(2)) for j in range(2))
  assert sum(z)==sum(v)
  assert sum(abs(x) for x in z)<=sum(abs(x) for x in v)
  assert sum(max(0,-x) for x in z)<=F(1,4)
  n+=1
k=(row(F(1,10)),row(F(1,2)))
z=tuple(sum(v[i]*k[i][j] for i in range(2)) for j in range(2))
assert z==(0,1) and all(x>0 for r in k for x in r)
print(f'{n} exact signed Markov push-forward controls; strictly positive kernel can leave an individual zero')
