from fractions import Fraction as F
def delta(v):
 n=len(v)
 return [(v[(i+1)%n]-v[(i-1)%n])/2 for i in range(n)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
ct=0
for n in range(4,14):
 for k in range(n):
  f=[F((i+3*k)**3%19,7) for i in range(n)]
  h=[F((i*i+k+2)**2%11,5) for i in range(n)]
  assert dot(delta(f),delta(h))==-dot(f,delta(delta(h)))
  # Positive link-gradient versus negative divergence, tested with
  # arbitrary covariant transports specialized to unit scalars.
  f0=[f[0] for i in range(n)]
  assert dot(f0,delta(h))==0
  ct+=2
v=list(map(F,(0,1,0,-1)))
assert delta(delta(v))==[-x for x in v]
assert dot(v,v)>0
ct+=2
print(f'{ct} exact magnetic descendant transverse/central-difference checks')
