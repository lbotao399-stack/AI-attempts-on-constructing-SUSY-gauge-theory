"""Finite symbolic fixtures only. Run with python3 -I -B."""
from fractions import Fraction as Q
from math import factorial as fact
from itertools import product

def mm(a,b): return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
def T(a): return tuple(zip(*a))
def chain(a,*args):
    for b in args: a=mm(a,b)
    return a
def power(a,n):
    b=((1,0),(0,1))
    for _ in range(n): b=mm(b,a)
    return b
def inv(a):
    (s,t),(u,v)=a; d=s*v-t*u
    return ((Q(v,d),Q(-t,d)),(Q(-u,d),Q(s,d)))
def tr(a):return a[0][0]+a[1][1]
sews=0
for m,n,t in product(range(1,6),range(1,6),range(1,4)):
    j=((1,m),(0,n)); k=((t+1,1),(1,2*t)); c=mm(j,T(j)); tt=chain(T(j),k,j)
    a=((1,2-m),(n,-1)); b=((-t,n),(1,m+1))
    aa=chain(inv(j),inv(k),a,k,b,j); bar=chain(T(j),T(b),k,T(a),j)
    assert mm(T(aa),tt)==bar and chain(TT:=T(bar),bar)==chain(T(j),a,k,b,c,T(b),k,T(a),j)
    for deg in range(2,8):
        assert tr(chain(power(tt,deg),aa,T(aa)))==tr(chain(power(tt,deg-2),T(bar),bar))
        sews+=1

def moment(e):
    if any(x%2 for x in e):return Q(0)
    val=Q(1); h=sum(e)//2
    for x in e:val*=Q(fact(x),2**(x//2)*fact(x//2))
    return val/(2**h*fact(h+1))
def row(a,h):return moment([x+y for x,y in zip(a,h)])/prod(fact(y) for y in h)
def prod(z):
    v=1
    for x in z:v*=x
    return v
def add(e,w):return tuple(x+y for x,y in zip(e,w))
poiss=0; deriv=0
Z=(0,0,0,0)
for a in product(range(3),repeat=4):
    for h in product(range(3),repeat=4):
        lhs=Q(0)
        for i in range(4):
            e=tuple(2 if u==i else 0 for u in range(4))
            lhs+=(h[i]+2)*(h[i]+1)*row(a,add(h,e))
        assert lhs==row(a,h);poiss+=1
        for p in ((1,1,0,0),(0,2,1,1),(3,0,0,3)):
            assert row(a,add(h,p))*prod(Q(fact(s+d),fact(s)) for s,d in zip(h,p))==row(add(a,p),h)
            deriv+=1
# Nonremovable-pole recurrence and integral-SU(2) charge pair (not a simulated physical expectation).
poles=0
for w in map(Q,(2,3,5,7,11)):
    cc=(w+1/w)/2
    coeff=lambda n:w**(-abs(n))/((w-1/w)/2)
    for n in range(-21,22):
        assert cc*coeff(n)-(coeff(n-1)+coeff(n+1))/2==(n==0)
        assert coeff(-n)+coeff(n)>0
        poles+=1
    assert cc-(w+1/w)/2==0 and w-1/w>0
print(f"{sews} noncommuting clock/thermal fixtures; {poiss} exact S3 massive PDE coefficients; {deriv} ordered multiplier jets; {poles} pole recurrence and noncancellation guards")
rows=list(product(range(2),repeat=2))
def diag(f): return tuple(tuple(f(s) if s==u else 0 for u in rows) for s in rows)
k=tuple(tuple(2**sum(a==b for a,b in zip(s,u)) for u in rows) for s in rows)
x=chain(k,diag(lambda s:2 if s[0]==s[1] else 1),k)
f=diag(lambda s:1-2*s[0]);g=diag(lambda s:1-2*s[1])
tr4=lambda mat:sum(mat[i][i] for i in range(4))
assert Q(tr4(chain(x,x,x,x,f,g))-tr4(chain(x,x,x,f,x,g)),tr4(chain(x,x,x,x)))==Q(38400,1353377)
print("checked exact two-site disjoint-coordinate energy example")
