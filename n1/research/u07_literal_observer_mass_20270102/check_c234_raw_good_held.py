"""Exact rational periodic raw plaquette tests and held-profile scaling.
Synthetic SU(2) fields and labels, not selected physical bank.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import defaultdict
import random
rng=random.Random(20270102)
one=(F(1),F(0),F(0),F(0))
n=19

def mul(u,v):
    a,b,c,d=u;e,f,g,h=v
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def inv(u):return (u[0],-u[1],-u[2],-u[3])
def r2(u):
    assert sum(z*z for z in u)==1
    return 2*(1-u[0])
def direction(a,t):
    # rational half angle, chord 4|t|/(1+t²)
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    q=[F(0)]*4;q[0]=c*c-s*s;q[a+1]=2*c*s
    return tuple(q),2*abs(s)
def step(x,a,s):return tuple((v+s)%n if i==a else v for i,v in enumerate(x))
def walk(U,x,d):
    q=one;read={x}
    for a,s in d:
        y=step(x,a,s)
        p=x if s==1 else y
        u=U.get((p,a),one)
        if s<0:u=inv(u)
        q=mul(q,u);x=y;read.add(x)
    return q,x,read
def canonical(x,y):
    # literal lifted coordinates used only for small displacements here
    steps=[]
    for a in range(4):
        d=(y[a]-x[a]+n//2)%n-n//2
        steps.extend([(a,1 if d>0 else -1)]*abs(d))
    return steps
def face(U,x,a,b):
    q,y,X=walk(U,x,[(a,1),(b,1),(a,-1),(b,-1)])
    assert y==x
    return q,X
def inc(X):
    faces=set()
    for x in X:
        for a in range(4):
            for b in range(a+1,4):
                faces.update(((x,a,b),(step(x,a,-1),a,b),
                    (step(x,b,-1),a,b),(step(step(x,a,-1),b,-1),a,b)))
    return faces
def good(U,X,t):
    return all(r2(face(U,x,a,b)[0])<=t*t for x,a,b in inc(X))
def based(U,root,x,a,b,route=None):
    route=canonical(root,x) if route is None else route
    q,y,X=walk(U,root,route)
    assert y==x
    f,Fx=face(U,x,a,b)
    z=mul(mul(q,f),inv(q))
    assert r2(z)==r2(f)
    return tuple(2*s for s in z[1:]),X|Fx

def eps(a):
    if len(set(a))<3:return 0
    return (-1)**sum(a[i]>a[j] for i in range(3) for j in range(i+1,3))
def term(K):
    d=len(K)
    if d==2:return sum(K[0][a]*K[1][a] for a in range(3))
    if d==3:return sum(eps(a)*prod(K[j][a[j]] for j in range(3))
                       for a in product(range(3),repeat=3))
    return sum(K[0][a]*K[1][a]*K[2][b]*K[3][b] for a,b in product(range(3),repeat=2))

raw_cases=0
failed_remote=0
for d,g in product((2,3,4),(F(1,32),F(1,64),F(1,128))):
    for trial in range(4):
        root=(0,0,0,0)
        good_q,small=direction(0,g/10)
        t=8*small
        U={}
        args=[]
        for j in range(d):
            x=(j*2+1,1,0,0)
            a,b=1,2
            U[x,a]=direction((j+trial)%3,g/10)[0]
            args.append((x,a,b))
        # True distant failed-remote test in a complete larger halo.
        hard_q,hard=direction(2,F(1,5))
        hard_site=(11,11,11,11)
        U[hard_site,0]=hard_q
        assert r2(face(U,hard_site,0,1)[0])>t*t
        K=[];X=set()
        for x,a,b in args:
            k,Y=based(U,root,x,a,b)
            K.append(k);X.update(Y)
        assert good(U,X,t)
        assert not good(U,X|{hard_site},t)
        failed_remote+=1
        val=term(K)
        assert abs(val)<=3**d*(2*t)**d
        beta=1/g**2
        raw_exp=val*(beta if d>2 else 1)*F(2,3)
        assert abs(raw_exp)<=3**d*(2*t)**d*(beta if d>2 else 1)
        raw_cases+=1
        # G_X false is exact zero exponent; alter one actual face.
        U[args[0][0],args[0][1]]=hard_q
        assert not good(U,X,t)

# Missing actual support corners can miss a bad incident test
# even while the raw based face itself is unchanged.
root=(0,0,0,0);a,b=0,1
_,corner=face({},root,a,b)
q,rr=direction(0,F(1,5))
U={(step(step(root,a,1),b,1),2):q}
t=rr/2
assert good(U,{root},t)
assert not good(U,corner,t)
assert r2(face(U,root,a,b)[0])==0

# Held normalized profile jets: using a/t=s0+v+(t/2)v²
# local Taylor expansions with inverse transition scale exactly
# canceled by argument factors, coefficients uniformly bounded.
def pmul(a,b):
    out=[F(0)]*7
    for j,x in enumerate(a):
        for k,y in enumerate(b[:7-j]):out[j+k]+=x*y
    return out
def padd(a,b):return [x+y for x,y in zip(a,b)]
for g in (F(1,16),F(1,64),F(1,256),F(1,1024)):
    a=[F(1,3),F(1),g/2,F(0),F(0),F(0),F(0)]
    profile=padd([F(1),F(0),F(0),F(0),F(0),F(0),F(0)],[-x for x in pmul(a,a)])
    hard=pmul(profile,profile)
    assert max(abs(x) for x in hard)<=10
print('PASS',raw_cases,'actual periodic based-face good tests;',
      failed_remote,'own-good/distant-bad illustrative remote failures;',
      'complete-corner predicate witness and held normalized profile jet checks.')
