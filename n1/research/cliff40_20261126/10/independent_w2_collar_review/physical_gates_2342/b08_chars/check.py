from itertools import product
def path(t,odd,steps):
 g=[t,odd,0,0]; mon=set()
 for j,sgn in steps:
  if sgn<0:g[j]-=1
  if j==2 and g[1]%2: mon.symmetric_difference_update({g[0]%36})
  if sgn>0:g[j]+=1
 return mon
for t,odd in product((0,12,35),(0,1)):
 for a,b in ((1,2),(0,2),(0,1),(0,3),(1,3),(2,3)):
  p=[(a,1),(b,1),(a,-1),(b,-1)]
  m=[path(t,odd,p[i:]+p[:i]) for i in range(4)]
  if (a,b)==(1,2):assert all(q=={t} for q in m)
  elif (a,b)==(0,2) and odd:
   assert sorted(map(sorted,m))==sorted([sorted({(t-1)%36,t})]*2+[sorted({t,(t+1)%36})]*2)
  else:assert all(not q for q in m)
assert 2*8*36**3==746496
print('PASS exact clover chars across actual AP seam, physical strip center-breaking Wilson factor')
