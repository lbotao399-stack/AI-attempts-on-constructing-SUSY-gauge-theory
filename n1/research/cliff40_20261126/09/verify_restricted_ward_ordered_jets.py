#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from math import factorial

# Squarefree formal coefficient identity: exact normalized log integral
# of exponent W(z)+sum_i s_i F_i(z), with arbitrary mixed ordered
# derivative tables. All finite fixture variables are commuting markers,
# but their mixed coefficient tables can be arbitrary.
def mul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if not i&j:out[i|j]=out.get(i|j,F(0))+x*y
    return {i:x for i,x in out.items() if x}
def add(a,b,c=F(1)):
    o=a.copy()
    for i,x in b.items():o[i]=o.get(i,F(0))+c*x
    return o
def exp_nil(a,n):
    out={0:F(1)}; pw={0:F(1)}
    for k in range(1,n+1):
        pw=mul(pw,a);out=add(out,pw,F(1,factorial(k)))
    return out
def log_unit(a,n):
    z=add(a,{0:F(1)},-1);out={};pw={0:F(1)}
    for k in range(1,n+1):
        pw=mul(pw,z);out=add(out,pw,F((-1)**(k+1),k))
    return out
def parts(items):
    if not items:
        yield []
        return
    x=items[0]
    for ps in parts(items[1:]):
        yield [[x]]+[p[:] for p in ps]
        for j in range(len(ps)):
            q=[p[:] for p in ps];q[j].append(x);yield q
def cum(fs,p):
    m=len(fs); o=F(0)
    for ps in parts(list(range(m))):
        v=F((-1)**(len(ps)-1)*factorial(len(ps)-1))
        for block in ps:
            vv=F(0)
            for y,py in enumerate(p):
                z=py
                for j in block:z*=fs[j][y]
                vv+=z
            v*=vv
        o+=v
    return o

count=0; assign=0
for m,r in product(range(1,4),range(0,4)):
    n=m+r
    if n>6:continue
    for seed in (1,4,7):
        p=[F(1+seed%3,10),F(3,10),F(6-seed%3,10)]
        def coeff(kind,mask,y):
            return F(((seed+kind*7+mask*3+y*5)**2%11)-5,7)
        integrated={}
        for y,py in enumerate(p):
            expn={}
            for zmask in range(1,1<<r):
                expn[zmask<<m]=coeff(0,zmask,y)
            for i in range(m):
                for zmask in range(1<<r):
                    expn[(1<<i)|(zmask<<m)]=coeff(i+1,zmask,y)
            integrated=add(integrated,exp_nil(expn,n),py)
        lhs=log_unit(integrated,n).get((1<<n)-1,F(0))
        rhs=F(0)
        for ps in parts(list(range(n))):
            fs=[];valid=True
            for block in ps:
                u=[j for j in block if j<m]
                if len(u)>1:valid=False;break
                zmask=sum(1<<(j-m) for j in block if j>=m)
                kind=u[0]+1 if u else 0
                fs.append([coeff(kind,zmask,y) for y in range(3)])
            if valid:
                rhs+=cum(fs,p);assign+=1
        assert lhs==rhs,(m,r,seed,lhs,rhs)
        count+=1

loss=0
for r in range(20):
    for n1 in range(r+1):
        for n2 in range(r-n1+1):
            assert int(n1>0)+int(n2>0)<=min(r,2);loss+=1
    exponent=-F(3+r-min(r,2),2)+F(11+2*r,100)
    assert exponent<=-F(135,100)<-F(11,10)
# Fixed tuple mark read support / anchor geometry inequality.
mark=0
for n in range(3,10):
    d=lambda x,y:min((x-y)%n,(y-x)%n)
    for root,anchor,b in product(range(n),repeat=3):
        ell=d(anchor,b)+1
        assert d(root,b)<=d(root,anchor)+ell
        q=d(root,b);a=d(root,anchor)
        assert 1+q<=(1+a)*(1+ell)
        mark+=1
print(f'PASS {count} exact mixed normalized log jets, {assign} valid derivative partitions, {loss} two-factor loss cases, {mark} mark-anchor reserves, scaled exponents')
