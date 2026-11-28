from itertools import product, combinations
def sh(x,k):return tuple((t+(i==k))%6 for i,t in enumerate(x))
I=(1,0,0,0); T=(0,1,0,0)
def conj(u):return (u[0],-u[1],-u[2],-u[3])
def mul(u,v):
 a,b,c,d=u;e,f,g,h=v
 return(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
star={( (1,)+p,0) for p in product(range(6),repeat=3) if sum(x!=0 for x in p)<=1 and all(x in (0,1,5) for x in p)}
assert len(star)==7
e=((1,0,5,5),0); leaves={((1,0,5,0),0),((1,0,0,5),0)}
hit=[]
for x in product(range(6),repeat=4):
 for i,j in combinations(range(4),2):
  face=[((x,i),True),((sh(x,i),j),True),((sh(x,j),i),False),((x,j),False)]
  fs={edge for edge,sgn in face}
  if e in fs and fs&star: hit.append((face,fs&star))
assert len(hit)==2 and set.union(*(h[1] for h in hit))==leaves
def trace(s,face):
 out=I
 for edge,sgn in face:
  x,k=edge
  q=s if edge==e else T if k==0 and x[0]==1 else I
  out=mul(out,q if sgn else conj(q))
 return out[0]
assert all(trace(T,face)==1 and trace(I,face)==0 for face,ls in hit)
assert sum((x-y)**2 for x,y in zip(T,I))==2 and sum((x+y)**2 for x,y in zip(T,I))==2
print('PASS actual original q-shared diagonal far-mark T→I changes BOTH genuine neighboring q-shared plaquettes 1→0')
