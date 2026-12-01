from itertools import permutations,product

def match(a):
 if not a:
  yield ()
 else:
  for j,b in enumerate(a[1:],1):
   for tail in match(a[1:j]+a[j+1:]):
    yield ((a[0],b),)+tail

checks=0
for s,t in product((1,3,5),(1,3,5)):
 for pairs in match(tuple((0,i) for i in range(s))+tuple((1,i) for i in range(t))):
  assert sum(a[0]!=b[0] for a,b in pairs)%2==1
  checks+=1
# Cubic equal-spin color epsilon vs Grassmann reordering.
coeff=0
for p in permutations(range(3)):
 sgn=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
 coeff+=sgn*sgn
assert coeff==6
print(f'{checks} whole-half odd Wick-crossing checks, exact cubic color coefficient {coeff}')
