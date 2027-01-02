import random
r=random.Random(866)
for _ in range(10000):
  n=r.randrange(3,40); c=[r.randrange(n) for _ in range(4)]
  x=[r.randrange(n) for _ in range(4)]
  perm=list(range(4));r.shuffle(perm)
  sign=[r.choice([-1,1]) for _ in range(4)]
  i=r.randrange(4)
  paper=[(v+1+u)%n for v,u in zip(c,x)]
  native=[0]*4; signed_paper=c.copy()
  for k in range(4):
    j=perm[k]
    native[j]=(sign[k]*x[k])%n
    signed_paper[j]=(c[j]+1+sign[k]*(paper[k]-c[k]-1))%n
  if sign[i]<0:
    native[perm[i]]=(native[perm[i]]-1)%n
    signed_paper[perm[i]]=(signed_paper[perm[i]]-1)%n
  assert [(x-cj-1)%n for x,cj in zip(signed_paper,c)]==native
print("PASS 10000 cut-aligned native/Paper signed predecessor coordinate cases")
