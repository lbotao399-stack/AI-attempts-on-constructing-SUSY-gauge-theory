from itertools import product,permutations
n=0
for N in (3,4,5):
 cut=(0,1,2,0);root=(N-1,0,1,2)
 def path_ap(x,p):
  s=1;x=list(x)
  for j,d in p:
   pre=x[j] if d>0 else (x[j]-1)%N
   if pre==cut[j]:s=-s
   x[j]=(x[j]+d)%N
  return s,tuple(x)
 for p in permutations(range(4)):
  for signs in product((-1,1),repeat=4):
   path=[(p[j],d*signs[j])for j,d in [(0,1),(1,-1),(2,1),(3,-1),(0,-1),(2,1),(2,1),(1,1)]]
   d=[sum(s for j,s in path if j==i)for i in range(4)]
   canonical=sum(([(j,1 if v>=0 else -1)]*abs(v) for j,v in enumerate(d)),[])
   assert path_ap(root,path)==path_ap(root,canonical)
   s,x=path_ap(root,canonical);t,y=path_ap(root,canonical+[(p[2],signs[2])]*N)
   assert x==y and t==-s
   n+=1
print("PASS",n,"exact physical AP same-lift and winding checks")
