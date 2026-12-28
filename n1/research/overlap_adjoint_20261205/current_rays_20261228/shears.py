"""Exact independent controls for Shears.md. Taylor coefficients, no dependencies."""
from functools import lru_cache
from collections import Counter
from itertools import product
from math import gcd
assert __debug__
zero = (0,0)
unit = ((1,0),(0,1))
cubes = ((3,0),(0,3))


def layer(d):
    return [(a,d-a) for a in range(d+1)]


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])


def inc(z,w,n):
    if n:
        z[w] += n
        if not z[w]:
            del z[w]


def coefficient(z,kind,A,c=1,p=None):
    if min(A)<0:
        return
    if p is not None:
        A=add(A,unit[p])
        c*=A[p]
    inc(z,(kind,A),c)


# Replace J_0 and J_1 by their scalar gradients, B by twice the signed curl.
def D(slot,weight=2):
    k,A=slot
    z=Counter()
    if k in (0,1):
        coefficient(z,'S',A,p=k)
    if k=='B':
        coefficient(z,0,A,weight,1)
        coefficient(z,1,A,-weight,0)
    return dict(z)


# Twice the formal odd operator for a single monomial g.
def K(slot,g):
    k,A=slot
    m=sub(A,g)
    z=Counter()
    if k=='S':
        for i,s in ((0,1),(1,-1)):
            coefficient(z,1-i,add(m,unit[i]),2*s*g[i])
            coefficient(z,1-i,m,2*s,i)
    if k in (0,1):
        coefficient(z,'B',add(m,unit[k]),2*g[k])
        coefficient(z,'B',m,p=k)
    return dict(z)


# Target-side pullback. Compute vector field and cotangent actions
# separately, without using D or K.
def lie(slot,g,tensor=True):
    k,A=slot
    z=Counter()
    for i,s in ((0,1),(1,-1)):
        exp=sub(g,unit[i])
        if min(exp)<0:
            continue
        rem=sub(A,exp)
        coefficient(z,k,rem,s*g[i],1-i)
        if tensor and k in (0,1):
            coefficient(z,1-i,add(rem,unit[k]),s*g[i]*exp[k])
    return dict(z)


def extend(p,f):
    z=Counter()
    for a,q in p.items():
        for b,v in f(a).items():
            inc(z,b,q*v)
    return dict(z)


def cartan(slot,g,weight=2):
    z=Counter(extend(K(slot,g),lambda s:D(s,weight)))
    for k,v in extend(D(slot,weight),lambda s:K(s,g)).items():
        inc(z,k,v)
    return dict(z)


def rank(columns):
    piv={}
    for col in columns:
        a=Counter(col)
        while a:
            i=min(a)
            if i not in piv:
                piv[i]=a
                break
            b=piv[i]
            m,n=b[i],a[i]
            g=gcd(m,n)
            a=Counter({j:(m//g)*v for j,v in a.items()})
            for j,v in b.items():
                inc(a,j,-(n//g)*v)
    return len(piv)


def stack(kinds,d,fields=cubes,tensor=True):
    return rank(lie((k,A),g,tensor) for g in fields
                for k in kinds for A in layer(d+1))


def ranks():
    totals=[0,0]
    for d in range(65):
        t=stack((0,1),d)
        n=stack(('S',),d)
        assert n==(d+1 if d else 0) and t==2*(d+1)
        assert stack(('B',),d,fields=cubes[:1])==d
        totals[0]+=n
        totals[1]+=t
    assert stack((0,1),0,tensor=False)==0
    print("orders 0..64 scalar",totals[0],"one-form",totals[1])
    print("omitted cotangent term at order zero 0 of 2")


def identity():
    total=wrong=0
    for degree in range(1,6):
        for g in layer(degree):
            for d in range(13):
                for slot in product(('S','B',0,1),layer(d)):
                    lhs=cartan(slot,g)
                    assert lhs=={a:2*q for a,q in lie(slot,g).items()}
                    assert not extend(D(slot),D)
                    total+=1
                    wrong += (lhs!=cartan(slot,g,1))
    assert wrong
    print("Cartan and square",total,"wrong curl factor failures",wrong)


# Evaluate in three colors before applying the odd replacement.
# A monomial has at most two factors, stored as (type,color,index).
def pair(z,a,b,m):
    if a==b and a[0]=='c':
        return
    if a>b:
        if a[0]==b[0]=='c':
            m=-m
        a,b=b,a
    inc(z,(a,b),m)


@lru_cache(None)
def evaluate(slot):
    k,A=slot
    z=Counter()
    for i in range(A[0]+1):
        for j in range(A[1]+1):
            u=(i,j)
            v=sub(A,u)
            for t in range(3):
                if k=='S':
                    pair(z,('c',t,add(u,unit[0])),('c',t,add(v,unit[1])),
                         (u[0]+1)*(v[1]+1))
                elif k=='B':
                    pair(z,('b',t,u),('b',t,v),1)
                else:
                    pair(z,('c',t,add(u,unit[k])),('b',t,v),u[k]+1)
    return dict(z)


def replace(slot,g,graded=True):
    z=Counter()
    for w,n in evaluate(slot).items():
        for i,(typ,t,A) in enumerate(w):
            if typ!='c' or min(sub(A,g))<0:
                continue
            v=list(w)
            v[i]=('b',t,sub(A,g))
            sign=-1 if graded and i and w[0][0]=='c' else 1
            pair(z,*v,sign*2*n)
    return dict(z)


def real():
    total=wrong=0
    for g in layer(3):
        for d in range(9):
            for slot in product(('S','B',0,1),layer(d)):
                ref=extend(K(slot,g),evaluate)
                assert replace(slot,g)==ref
                total+=1
                wrong+=(replace(slot,g,False)!=ref)
    assert wrong
    print("color replacements",total,"ungraded failures",wrong)


if __name__=='__main__':
    identity()
    real()
    ranks()
    print('PASS')
