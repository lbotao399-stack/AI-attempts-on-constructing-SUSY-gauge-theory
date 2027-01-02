from random import Random
from fractions import Fraction as F
from itertools import product
r=Random(200709)
def mm(A,B):return [[sum(a*b for a,b in zip(A[i], [B[k][j] for k in range(3)])) for j in range(3)] for i in range(3)]
def absM(A):return [[abs(a) for a in row] for row in A]
for _ in range(500):
    # Real rational exact subset of the full complex norm triangle proof.
    M=[[[F(r.randrange(-7,8),5) for j in range(3)] for i in range(3)] for _ in range(r.randrange(1,6))]
    A=M[0];P=absM(M[0])
    for B in M[1:]:A=mm(A,B);P=mm(P,absM(B))
    assert all(abs(A[i][j])<=P[i][j] for i,j in product(range(3),repeat=2))
for _ in range(500):
    k=r.choice((1,2));colors=list(product(range(3),repeat=k))
    B={c:[[F(r.randrange(-9,10),7) for j in range(3)]for i in range(3)]for c in colors}
    cur=[[F(r.randrange(-5,6),5)for q in range(3)]for _ in range(k)]
    A=[[F(r.randrange(-5,6),5)for j in range(3)]for i in range(3)]
    def prod(xs):
        a=F(1)
        for x in xs:a*=x
        return a
    G=[[sum(prod(cur[q][c[q]]for q in range(k))*B[c][i][j]for c in colors)
        for j in range(3)]for i in range(3)]
    z=mm(G,A)
    for i,j in product(range(3),repeat=2):assert abs(z[i][j])<=sum(abs(B[c][i][e])for c in colors for e in range(3))
# exact negative-tie candidate shortest-route, oriented swap and winding count 
def shortest(x,y,n):
    w=[]
    for i,(a,b) in enumerate(zip(x,y)):
        t=(b-a)%n
        if 2*t>=n:t-=n
        w.extend([(i,1 if t>0 else -1)]*abs(t))
    return w
def moves(x,route,n):
    y=list(x)
    for i,v in route:y[i]=(y[i]+v)%n
    return tuple(y)
def inv(route):return [(i,-v)for i,v in reversed(route)]
for _ in range(1000):
    n=r.randrange(3,31);u=tuple(r.randrange(n)for i in range(4))
    w0=[(r.randrange(4),r.choice((-1,1))) for _ in range(r.randrange(1,30))]
    e=moves(u,w0,n);j=r.randrange(4);end=moves(e,[(j,1)],n)
    w=shortest(u,e,n)+[(j,1)]+inv(shortest(u,end,n))
    ell=len(w0);D=len(w)
    assert D<=2*ell+2
    loops=[]
    while True:
        q=next((i for i in range(len(w)-1) if w[i][0]>w[i+1][0]),None)
        if q is None:break
        x,y=w[q:q+2]
        loops.append(w[:q]+[x,y,(x[0],-x[1]),(y[0],-y[1])]+inv(w[:q]))
        w=w[:q]+[y,x]+w[q+2:]
    for i in range(4):
        net=sum(v for j0,v in w if j0==i);assert net%n==0
        loops.extend([[(i,1 if net>0 else -1)]*n]*(abs(net)//n))
    assert len(loops)<=(2*ell+3)**2
    assert all(len(a)<=4*ell+4 for a in loops)
print('PASS 500 grouped matrix positive path cases, 500 actual measured color cases, 1000 canonical lift/loop counts')
