"""Exact finite no-wrap geometry, AP seam, and floor mesh mutation tests.

The test-profile values are on finite sampled points, not a claim of a
physical gauge expectation or a new analytic support/uniformity proof.
"""
from itertools import product
from fractions import Fraction as Q
from math import floor

def rep(N,x):
    r=x%N
    return r if 2*r<=N else r-N
def allowed(N,r):return -N<2*r<=N
def strict(N,a,x):return -a*N<2*x<a*N
def seam(N,x):return -1 if x%N==N//2 else 1
def winding(N,x,d):return (rep(N,x)+d-rep(N,x+d))//N
def ap_word_sign(N,x,d,parities):
    return (-1)**(sum(winding(N,r,d)*b for r,b in zip(x,parities))%2)

repchecks=0;movechecks=0;unitchecks=0;hopchecks=0
for N in range(1,25):
    rs=[rep(N,x) for x in range(N)]
    assert len(set(rs))==N
    for x in range(-2*N,2*N+1):
        z=rep(N,x)
        assert allowed(N,z) and (z-x)%N==0
        assert [q for q in range(-N,N+1) if allowed(N,q) and (q-x)%N==0]==[z]
        repchecks+=1
    assert rep(N,N//2)==N//2
    for x in range(N):
        for d in range(-3*N,3*N+1):
            z=rep(N,x);r=rep(N,x+d)
            h=allowed(N,z+d)
            if h:assert r==z+d and winding(N,x,d)==0
            else:assert r!=z+d
            # Forward strict interior implies no wrap.
            if strict(N,Q(1),z+d):assert h
            # Backward inferred strict interior also implies no wrap.
            if strict(N,Q(1),r-d):assert h
            movechecks+=1
        assert seam(N,x)==((-1)**(winding(N,x,1)%2))
        if allowed(N,rep(N,x)+1):assert seam(N,x)==1
        unitchecks+=1
        # Signed unit covariance of the one-dimensional trivial-link hop
        # (algebraic boundary-sign check only).
        for y in range(N):
            H=lambda u,v:seam(N,u) if (u+1-v)%N==0 else 0
            assert H(x+1,y+1)==seam(N,x)*seam(N,y)*H(x,y)
            hopchecks+=1
print("centered representative/uniqueness",repchecks,"signed moves",movechecks,"unit seam",unitchecks,"hop sign identities",hopchecks)

# Exact sample f, supported on discrete tuples whose ORIGINAL and shifted
# lifted positions are both strictly interior. Allow repeated positions.
def profile(N,a,d,x):
    if all(strict(N,a,t) and strict(N,a,t+a*d) for t in x):
        return Q(1)+sum((j+1)*t*t+t for j,t in enumerate(x))
    return Q(0)
samplechecks=0;wrapchecks=0;coincidencechecks=0
for N in range(1,13):
    for d in range(-2*N,2*N+1):
        a=Q(2,3)
        for k in range(3):
            for x in product(range(N),repeat=k):
                f=profile(N,a,d,tuple(a*rep(N,r) for r in x))
                g=profile(N,a,d,tuple(a*(rep(N,r+d)-d) for r in x))
                h=all(allowed(N,rep(N,r)+d) for r in x)
                if not h:
                    assert not f and not g
                    wrapchecks+=1
                if len(set(x))<len(x):coincidencechecks+=1
                for ps in product((0,1),repeat=k):
                    assert g==ap_word_sign(N,x,d,ps)*f
                    samplechecks+=1
print("joint sampled-profile sign checks",samplechecks,"wrap two-zero checks",wrapchecks,"coincident tuples",coincidencechecks)

# Arbitrary signed integer four-dimensional path and coordinate convexity.
# Independent coordinatewise path enumeration, exact integer geometry.
def fit4(N,points,d):return all(-N<2*(p[i]+d[i])<N for p in points for i in range(4))
zero=(0,0,0,0);pathchecks=0;stepchecks=0
for N in range(3,9):
    for x in product((-1,0,1),repeat=4):
        # At least repeated points, plus a genuinely distinct second point.
        points=(x,x,tuple(-t for t in x))
        if not fit4(N,points,zero):continue
        for d in product(range(-2,3),repeat=4):
            if not fit4(N,points,d):continue
            z=list(d)
            old=sum(abs(t) for t in z)
            for i in range(4):
                while z[i]:
                    z[i]-=1 if z[i]>0 else -1
                    assert all(min(0,d[j])<=z[j]<=max(0,d[j]) for j in range(4))
                    assert fit4(N,points,z)
                    assert sum(abs(t) for t in z)==old-1
                    old-=1;stepchecks+=1
            assert tuple(z)==zero and old==0
            pathchecks+=1
print("four-dimensional monotone paths",pathchecks,"intermediate steps",stepchecks)

# Floor mesh errors and finite margin, including negative rational
# translations. Check both a fixed physical period and growing period.
floorchecks=0;marginchecks=0
for a in (Q(1),Q(2,3),Q(1,7),Q(3,10)):
    for i in range(-30,31):
        v=Q(i,13)
        z=a*floor(v/a)
        assert 0<=v-z<a
        floorchecks+=1
for grow in (False,True):
    points=((Q(-2,3),Q(1,4),Q(1,2),Q(-1,5)), (Q(1,3),Q(-1,4),Q(1,2),Q(1,5)))
    v=(Q(-7,5),Q(2,3),Q(-1,7),Q(7,8))
    B=max(abs(p[i]+v[i]) for p in points for i in range(4))
    B=max(B,max(abs(t) for p in points for t in p))
    delta=Q(1,4)
    for j in range(1,41):
        a=Q(1,j)
        N=j*j if grow else 8*j
        if a<delta and 2*(B+delta)<a*N:
            z=tuple(a*floor(t/a) for t in v)
            assert all(strict(N,a,p[i]) and strict(N,a,p[i]+z[i]) for p in points for i in range(4))
            marginchecks+=1
print("exact floor checks",floorchecks,"fixed/growing margin checks",marginchecks)

# Mutation witnesses at the exact cut/endpoint.
# Changing to [-N/2,N/2) while retaining actual floor seam invalidates
# "nonwrap implies no AP sign": x=2 on N=4 would be represented -2.
assert seam(4,2)==-1 and allowed(4,-2+1)
# Replacing strict support with both closed endpoints gives nonzero f at
# retained +half, but its translated support lies at excluded -half.
N=4;a=Q(1);x=2;d=-4
weak_f=lambda y:Q(1) if y==2 else Q(0)
assert -a*N<=2*rep(N,x)<=a*N and -a*N<=2*(rep(N,x)+d)<=a*N
assert weak_f(rep(N,x))==1 and weak_f(rep(N,x+d)-d)==0
# Missing AP signs fail actual covariance at a unit seam hop.
N=4;x=1;y=2
H=lambda u,v:seam(N,u) if (u+1-v)%N==0 else 0
assert H(x+1,y+1)==seam(N,x)*seam(N,y)*H(x,y)
assert H(x+1,y+1)!=H(x,y)
# Dropping margin and only checking exact endpoint fits is insufficient for
# the floor-discretized translate.
N=4;a=Q(1);x=Q(-3,2);v=Q(-1,5)
assert strict(N,a,x) and strict(N,a,x+v)
assert not strict(N,a,x+a*floor(v/a))
# Negative floor vs truncation toward zero changes the promised one-sided error.
v=Q(-1,5);a=Q(1)
assert not (0<=v-a*int(v/a)<a)
print("KILLED wrong representative endpoint, closed support relaxation, omitted AP hop sign, dropped floor margin, truncation-toward-zero")
print("PASS exact finite geometry/sign evidence only")
