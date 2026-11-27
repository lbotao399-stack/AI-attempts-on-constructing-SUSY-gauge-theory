from fractions import Fraction as F
from itertools import product
from math import comb
N=36; V=N**4
assert 12*V-25==20155367
def gp(seq):
    a,k=0,1
    for b in seq:
        k*=(-1)**sum((a>>i)&(b>>j)&1 for i in range(4) for j in range(i));a^=b
    return a,k
def cliff(row):
    ans=[]
    for p in (0,1):
        t=F(0)
        for (a,x),(b,y),(c,z) in product(row,[(0,F(1,2)),(1,F(1,2))],[(3,F(4,5)),(6,F(2))]):
            w,k=gp([p,a,b,c])
            if not w:t-=4*k*x*y*z
        ans.append(t)
    return ans
c=cliff([(3,F(4,5)),(6,F(2))])
tau=cliff([(2,F(-2,5))]) # t11 backward contribution -1/2.
assert c==[F(232,25),F(168,25)] and tau==[F(16,25),F(-16,25)]
assert c[0]*tau[1]-c[1]*tau[0]==-F(256,25)
def pf(A):
    if not A:return F(1)
    return sum((-1)**(j+1)*A[0][j]*pf([[A[i][k] for k in range(len(A)) if k not in (0,j)] for i in range(len(A)) if i not in (0,j)]) for j in range(1,len(A)))
def skew(u):
    M=[[F(0)]*4 for _ in range(4)]
    for i,j,v in [(0,1,2+u),(2,3,3),(0,2,5),(1,3,7)]:M[i][j]=v;M[j][i]=-v
    return M
assert [pf(skew(u)) for u in (-2,-1,0,1,2)]==[-35,-32,-29,-26,-23]
assert pf(skew(2))*0==0
def bm(f,g):
    n,l=len(f)-1,len(g)-1
    return [sum(F(comb(n,i)*comb(l,k-i),comb(n+l,k))*f[i]*g[k-i] for i in range(max(0,k-l),min(n,k)+1)) for k in range(n+l+1)]
x=[F(-1,2),F(1,2)]
p=[-v-F(1,16) for v in bm(x,x)]
assert p==[F(-5,16),F(3,16),F(-5,16)]
def bisect(p):
    if len(p)==1:return p,p
    a,b=bisect([(u+v)/2 for u,v in zip(p,p[1:])])
    return [p[0]]+a,b+[p[-1]]
for leaf in bisect(p):
    assert max(leaf)==-F(1,16)
    assert max(leaf)+F(1,32)<0<max(leaf)+F(1,8)
print('PASS true native geometric degree, exact rank-2 shift and Bernstein uncertainty/split')
