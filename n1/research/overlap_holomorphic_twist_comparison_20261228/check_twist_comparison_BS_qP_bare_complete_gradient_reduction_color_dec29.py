from itertools import product,permutations
def eps(a,b,c):return 0 if len({a,b,c})<3 else (-1)**sum(x>y for x,y in [(a,b),(a,c),(b,c)])
def par(a):return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
for hit in [0,1]:
 for d,e,f in permutations(range(3)):
  sg=par([e,d,f] if hit==0 else [e,f,d])
  c1=c2=cs=cf=0
  for A,D,C in product(range(3),repeat=3):
   pc=eps(A,f,D) if hit==0 else eps(f,A,D)
   c1+=pc*eps(A,D,C)*eps(C,e,d)*sg
   c2+=pc*eps(A,e,C)*eps(C,D,d)*sg
   cf+=pc*eps(D,e,C)*eps(A,C,d)*sg
  for A,B,D in product(range(3),repeat=3):
   pc=eps(A,B,D) if hit==0 else eps(B,A,D)
   cs+=pc*eps(B,e,f)*eps(A,D,d)*sg
  assert c1==2*c2 and cs==-c1 and cf==c2 and c1!=0
  print(hit,d,e,f,c1,c2,cs,cf)
print('PASS full P source per-row color Ward 12')
