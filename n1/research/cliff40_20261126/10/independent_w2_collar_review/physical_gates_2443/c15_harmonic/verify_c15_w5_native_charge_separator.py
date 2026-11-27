from itertools import product
from fractions import Fraction as F
from collections import Counter
def P(n):
 q=Counter()
 for j,k,l in product(range(n+1),repeat=3):
    m=n-j-k-l
    if m>=0:q[l-m]+=1
 return q
D=48; L=12
for n in range(D+1):
 p=P(n); q=P(n-2) if n>=2 else Counter()
 assert [p[m]-q[m] for m in range(-n,n+1)]==[n-abs(m)+1 for m in range(-n,n+1)]
N=lambda m:(D-abs(m)+1)*(D-abs(m)+2)//2
assert (sum((j+1)**2 for j in range(D+1)))**2==1634180625
assert sum(N(m)**2 for m in range(-2*L,2*L+1))==28754585
assert N(0)**2==1500625
sites=list(product((0,1),repeat=4))
def step(x,j):return tuple((v+(i==j))%2 for i,v in enumerate(x))
a,b,c,d=(0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,0,0)
face={a,b,c,d}
ex={step(a,2):2,step(d,3):3}
P={x:[0]*4 for x in face}
for x,j in product(sites,range(4)):
 y=step(x,j)
 if (x in face)!=(y in face):
    node,o=(x,y) if x in face else (y,x)
    P[node][ex.get(o,0)]+=1
assert [P[x] for x in (a,b,c,d)]==[[2,0,2,0],[4,0,0,0],[4,0,0,0],[2,0,0,2]]
# Left iσ1 as real quaternion J, choose compatible oriented second/third axes.
J=lambda x:(-x[1],x[0],-x[3],x[2])
R=lambda x:(x[0],x[1],F(3,5)*x[2]-F(4,5)*x[3],F(4,5)*x[2]+F(3,5)*x[3])
I=[tuple(int(i==j) for i in range(4)) for j in range(4)]
assert all(R(J(x))==J(R(x)) for x in I)
assert R(P[b])==tuple(P[b]) and R(P[a])!=tuple(P[a]) and R(P[d])!=tuple(P[d])
assert [I[0],J(I[0]),I[2],J(I[2])]==I  # forcing two fixed vectors and their J partners forces identity
print("PASS exact S3 charge counts and genuine labeled external centralizer countercontrol")

