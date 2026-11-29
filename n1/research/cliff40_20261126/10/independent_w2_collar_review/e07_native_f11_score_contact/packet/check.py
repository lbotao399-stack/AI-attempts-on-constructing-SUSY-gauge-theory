from fractions import Fraction as F
from itertools import permutations,product
from math import prod

def mul(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def det(a):
 n=len(a)
 return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def inv(a):
 n=len(a); d=det(a)
 return [[F((-1)**(i+j)*det([[a[r][c] for c in range(n) if c!=i] for r in range(n) if r!=j]),d) for j in range(n)] for i in range(n)]
def col_det(a,*changes):
 n=len(a); ans=0
 for cinds in permutations(range(n),len(changes)):
  tmp=[list(r) for r in a]
  for idx,b in zip(cinds,changes):
   for i in range(n):tmp[i][idx]=b[i][idx]
  ans+=det(tmp)
 return ans

def moment(x):
 if any(i%2 for i in x): return F(0)
 return F(prod(j for i in x for j in range(1,i,2)),prod(range(4,sum(x)+3,2)))
def mprod(x,y):return tuple(i+j for i,j in zip(x,y))
def rhs(x,y):
 v=F(0)
 for i in range(4):
  if x[i]*y[i]:
   e=list(mprod(x,y));e[i]-=2
   v+=x[i]*y[i]*moment(e)
 return v-sum(x)*sum(y)*moment(mprod(x,y))
def main():
 # Real coherent-form algebra fixture; not a native lattice sample.
 a=F(1,4); B=[[F(2),F(1,3)],[F(1,3),F(3)]]; P=[[0,F(2,5)],[-F(2,5),0]]
 K=[r+[-a*x for x in s] for r,s in zip(B,P)]+[[-a*x for x in s]+r for r,s in zip(B,P)]
 D=[[F(1,7),0,0,F(1,13)],[0,0,-F(1,13),0],[0,F(1,13),F(1,7),0],[-F(1,13),0,0,0]]
 S=[[F(i==1 and j==0) for j in range(4)] for i in range(4)]
 G=inv(K); d=det(K); gd=mul(G,D); gs=mul(G,S)
 assert F(col_det(K,D),d)==tr(gd) and F(col_det(K,S),d)==tr(gs)
 dd=F(col_det(K,D,S),d); assert dd==tr(gd)*tr(gs)-tr(mul(gd,gs))
 sq=dd/2-F(col_det(K,D)*col_det(K,S),4*d*d)
 assert sq==tr(gd)*tr(gs)/4-tr(mul(gd,gs))/2
 assert tr(mul(gd,gs))!=0
 # Adding a mixed literal K term contributes precisely its own contact trace.
 C=[[F(i==0 and j==0,17) for j in range(4)] for i in range(4)]
 assert (F(col_det(K,C),d)+dd)/2-F(col_det(K,D)*col_det(K,S),4*d*d)==sq+tr(mul(G,C))/2
 n=0
 for y in product(range(4),repeat=4):
  for i in range(4):
   x=tuple(int(j==i) for j in range(4))
   assert rhs(x,y)==3*moment(mprod(x,y));n+=1
   for j in range(4):
    z=mprod(x,tuple(int(k==j) for k in range(4)))
    assert rhs(z,y)==8*(moment(mprod(z,y))-F(i==j,4)*moment(y));n+=1
 print(f'PASS exact mixed determinant/positive-root contact and {n} spherical weak-form probes')
if __name__=='__main__':main()
