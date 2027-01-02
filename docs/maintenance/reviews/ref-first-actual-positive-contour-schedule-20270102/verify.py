from itertools import combinations,product
def wedge(q,j):
 dom=list(combinations(range(4),j)); cod=list(combinations(range(4),j+1))
 return [[sum(((-1)**sum(v<i for v in s)*q[i] for i in range(4) if i not in s and tuple(sorted((i,)+s))==t),0j) for s in dom] for t in cod]
def mul(A,B):return [[sum(a*b for a,b in zip(row,c)) for c in zip(*B)] for row in A]
def adj(A):return [[x.conjugate() for x in r] for r in zip(*A)]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def eye(n,c):return [[c if a==b else 0 for b in range(n)] for a in range(n)]
n=0
for q in product([0,1,1j,-1-1j],repeat=4):
 d1,d2,d3=[wedge(q,j) for j in [1,2,3]]
 s=sum((x*x.conjugate() for x in q),0j)
 assert mul(d2,d1)==[[0]*4 for _ in range(4)]
 assert mul(d3,d2)==[[0]*6]
 assert add(mul(adj(d2),d2),mul(d1,adj(d1)))==eye(6,s)
 assert add(mul(adj(d3),d3),mul(d2,adj(d2)))==eye(4,s)
 n+=1
candidates=[x for x in product([-2,-1,0,1,2],repeat=4) if any(x)]
for a in product([-1,0,1],repeat=4):
 for b in product([-1,0,1],repeat=4):
  nn=next((x for x in candidates if sum(u*v for u,v in zip(x,a))==sum(u*v for u,v in zip(x,b))==0),None)
  if nn is None:continue
  z=[(-1)**i*complex(a[i],b[i]) for i in [3,2,1,0]]
  assert mul(wedge(nn,3),[[u] for u in z])==[[0]]
  d2=wedge(nn,2); zz=[[u] for u in z]
  assert mul(d2,mul(adj(d2),zz))==[[sum(x*x for x in nn)*u] for u in z]
  n+=1
print('PASS:',n,'exact finite exterior/harmonic checks')
