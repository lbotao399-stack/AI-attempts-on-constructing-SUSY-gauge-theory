from fractions import Fraction as Q
from itertools import combinations,product

def diag(a):return tuple(tuple(Q(a[i]) if i==j else Q(0) for j in range(len(a))) for i in range(len(a)))
def t(a):return tuple(zip(*a))
def mul(a,b):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in t(b)) for row in a)
def scale(q,a):return tuple(tuple(q*v for v in row) for row in a)
def add(a,b):return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
def det(a):
 if not a:return Q(1)
 return sum((-1)**i*x*det(tuple(tuple(v for j,v in enumerate(r) if i!=j) for r in a[1:])) for i,x in enumerate(a[0]))
def psd(a):
 return all(det(tuple(tuple(a[i][j] for j in s) for i in s))>=0 for d in range(1,len(a)+1) for s in combinations(range(len(a)),d))

checks=0
for y,w,v in product((2,3,5),(1,2,4),product(range(-3,4),repeat=3)):
 Y=diag((y,y,5))
 D=((0,w,0),(-w,0,0),(0,0,0)); W=diag((w,w,0))
 outer=tuple(tuple(Q(x*z,64) for z in v) for x in v)
 X=add(Y,outer)
 assert psd(add(X,scale(-1,Y))) and psd(add(scale(2,Y),scale(-1,X)))
 assert mul(D,Y)==mul(Y,D)
 assert psd(add(scale(2,mul(mul(W,X),W)),scale(-1,mul(mul(D,X),t(D)))))
 checks+=1
for ell in range(400):
 c=Q(ell*(ell+2),4); d=ell+1
 assert Q(d**3)/(1+c)**4 <= Q(256,d**5)
 checks+=1
print(f'{checks} exact unprojected noncommuting cut-derivative comparisons and angular summand bounds')
