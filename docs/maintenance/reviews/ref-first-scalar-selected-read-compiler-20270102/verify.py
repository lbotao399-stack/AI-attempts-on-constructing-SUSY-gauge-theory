import random
r=random.Random(952)
n=0
for _ in range(200):
 # each source term has old raw/repaired site sets and all literal failed sites.
 # construct new structural records first, then graph; mandatory B once.
 bad=set(r.sample(range(20),r.randrange(0,7)))
 records={('B',x):{x} for x in bad}
 for k in range(r.randrange(1,15)):
  a=set(r.sample(range(20),r.randrange(1,7)))
  j=set(r.sample(range(20),r.randrange(1,7)))
  f=bad.intersection(a)
  records['S',k]=a|j|f
  assert a<=records['S',k]and j<=records['S',k]and f<=records['S',k]
  n+=len(f)+1
 keys=list(records);parent={k:k for k in keys}
 def find(k):
  while parent[k]!=k:k=parent[k]
  return k
 for a in keys:
  for b in keys:
   if records[a]&records[b]:parent[find(a)]=find(b)
 for k,s in records.items():
  if k[0]=='S':
   for x in bad&s:assert find(k)==find(('B',x))
 assert len([k for k in keys if k[0]=='B'])==len(bad)
print("PASS",n,"exact structural union/failed-site mandatory join diagnostics")
