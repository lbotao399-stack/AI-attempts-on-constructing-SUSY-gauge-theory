from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from collections import defaultdict
I=(F(1),F(0),F(0),F(0)); z=(F(0),)*3
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(c,a):return tuple(c*x for x in a)
def sub(a,b):return add(a,sc(-1,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def qmul(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def adj(a):return (a[0],-a[1],-a[2],-a[3])
def conj(a,b): return qmul(qmul(a,b),adj(a))
def act(a,b):return conj(a,(F(0),)+b)[1:]
def prod(xs):
    a=I
    for x in xs:a=qmul(a,x)
    return a
def ster(a):
    s=dot(a,a)
    return ((1-s)/(1+s),)+tuple(2*x/(1+s) for x in a)
def shift(x,i,delta=1):
    xx=list(x);xx[i]=(xx[i]+delta)%2;return tuple(xx)
def zn(sites):
    return {x:z for x in sites}
rng=Random(5521)
sites=list(product(range(2),repeat=4)); inds=list(range(4))
def plus(a,b):return {x:add(a[x],b[x]) for x in sites}
def minus(a,b):return {x:sub(a[x],b[x]) for x in sites}
def scale(c,a):return {x:sc(c,a[x]) for x in sites}
def ip(a,b):return sum(dot(a[x],b[x]) for x in sites)
for t in range(8):
    U={(i,x):ster(tuple(F(rng.randint(-2,2),13) for _ in range(3))) for i in inds for x in sites}
    def T(i,a):return {x:act(U[i,x],a[shift(x,i)]) for x in sites}
    def Ti(i,a):return {x:act(adj(U[i,shift(x,i,-1)]),a[shift(x,i,-1)]) for x in sites}
    def D(i,a):return minus(T(i,a),a)
    def Ds(i,a):return minus(Ti(i,a),a)
    def P(i,j,x):return prod([U[i,x],U[j,shift(x,i)],adj(U[i,shift(x,j)]),adj(U[j,x])])
    def TP(i,j,k,x):return conj(U[i,x],P(j,k,shift(x,i)))
    for i,j,k in combinations(inds,3):
        for x in sites:
            assert prod([P(i,j,x),TP(j,i,k,x),P(j,k,x)])==prod([TP(i,j,k,x),P(i,k,x),TP(k,i,j,x)])
    FF={(i,j):{x:tuple(F(rng.randint(-3,3),17) for _ in range(3)) for x in sites} for i,j in combinations(inds,2)}
    def form(i,j):
        if i==j:return zn(sites)
        if i>j:return scale(-1,FF[j,i])
        return FF[i,j]
    deform={}
    for i,j,k in combinations(inds,3):deform[i,j,k]=plus(minus(D(i,form(j,k)),D(j,form(i,k))),D(k,form(i,j)))
    cod={}
    for j in inds:
        a=zn(sites)
        for i in inds:a=plus(a,Ds(i,form(i,j)))
        cod[j]=a
    lhs=sum(ip(v,v) for v in deform.values())+sum(ip(v,v) for v in cod.values())
    lap=sum(ip(D(i,v),D(i,v)) for i in inds for v in FF.values())
    C=0
    for i,j,k in product(inds,repeat=3):
        if i==j:continue
        a=T(i,form(j,k)); b=T(j,form(i,k))
        pp={x:sub(act(P(i,j,x),b[x]),b[x]) for x in sites}
        C+=ip(a,pp)
    assert lhs==lap+C,(t,lhs-lap-C)
print("PASS actual periodic covariant Hodge 8 exact rational fields, 512 true cube braid identities")
