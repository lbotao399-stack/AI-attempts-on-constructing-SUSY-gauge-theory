from fractions import Fraction as F
from random import Random
from math import factorial
rng=Random(241)
Z=(F(0),)*3; Q0=(F(0),)*4; I=(F(1),F(0),F(0),F(0)); DEP=4
def add(*vs):return tuple(sum(c) for c in zip(*vs))
def sc(v,a):return tuple(a*x for x in v)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def br(a,b):return sc(cross(a,b),-2)
def nj(x):return tuple(sc(v,-1) for v in x)
def bch(x,y):
    a,b,c=x;d,e,f=y
    return (add(a,d),add(b,e,sc(br(a,d),F(1,2))),
            add(c,f,sc(add(br(a,e),br(b,d)),F(1,2)),sc(add(br(a,br(a,d)),br(d,br(d,a))),F(1,12))))
# Independent exact formal quaternion series for iPauli: imaginary
# product has negative cross product in the original axes.
def qm(a,b):
    a0=a[0];b0=b[0];v=a[1:];w=b[1:]
    return (a0*b0-dot(v,w),)+add(sc(v,b0),sc(w,a0),sc(cross(v,w),-1))
def qi(a):return (a[0],)+sc(a[1:],-1)
def qs_mul(a,b):
    return [sumq(qm(a[i],b[k-i]) for i in range(k+1)) for k in range(DEP+1)]
def sumq(qs):
    z=Q0
    for q in qs:z=add(z,q)
    return z
def ss_add(a,b):return [add(x,y) for x,y in zip(a,b)]
def ss_scale(a,s):return [sc(x,s) for x in a]
def ss_one():return [I]+[Q0]*DEP
def qexp(j):
    z=[Q0]+[(F(0),)+v for v in j]+[Q0]*(DEP-len(j))
    p=ss_one();r=ss_one()
    for k in range(1,DEP+1):
        p=qs_mul(p,z);r=ss_add(r,ss_scale(p,F(1,factorial(k))))
    return r
def qlog(a):
    z=ss_add(a,ss_scale(ss_one(),-1));p=ss_one();r=[Q0]*(DEP+1)
    for k in range(1,DEP+1):
        p=qs_mul(p,z);r=ss_add(r,ss_scale(p,F((-1)**(k+1),k)))
    return r
def jet(a):return tuple(a[k][1:] for k in range(1,4))
def rndv():return tuple(F(rng.randrange(-4,5),5) for _ in range(3))
def rndj():return tuple(rndv() for _ in range(3))
def avg(vs):return sc(add(*vs),F(1,len(vs)))
for _ in range(400):
    x,y=rndj(),rndj()
    assert jet(qlog(qs_mul(qexp(x),qexp(y))))==bch(x,y)
    assert bch(x,nj(x))==(Z,Z,Z)
# Complete pair reversal and exact third physical stationarity.
for _ in range(20):
    n=4;O=2
    p={}
    for x in range(n):
        for o in range(O):p[x,x,o]=(Z,Z,Z)
        for y in range(x+1,n):
            for o in range(O):
                p[x,y,o]=rndj();p[y,x,o]=nj(p[x,y,o])
    u=[sc(avg([p[x,y,o][0] for y in range(n) for o in range(O)]),-1) for x in range(n)]
    v=[sc(avg([add(p[x,y,o][1],sc(br(p[x,y,o][0],u[y]),F(-1,2))) for y in range(n) for o in range(O)]),-1) for x in range(n)]
    w=[]
    for x in range(n):
        vals=[]
        for y in range(n):
            for o in range(O):
                r=bch(bch((u[x],v[x],Z),p[x,y,o]),nj((u[y],v[y],Z)))
                vals.append(add(r[2],sc(r[0],-dot(r[0],r[0])/6)))
        w.append(sc(avg(vals),-1))
    assert add(*u)==add(*v)==add(*w)==Z
    for x in range(n):
        terms=[qs_mul(qs_mul(qexp((u[x],v[x],w[x])),qexp(p[x,y,o])),qexp(nj((u[y],v[y],w[y])))) for y in range(n) for o in range(O)]
        for k in range(1,4):assert sumq(q[k] for q in terms)[1:]==Z
# Normalized quaternion mean. Compute inverse square root as
# (1+a)^−1/2 exact binomial series, independently of log formula.
def normalize(M):
    q=qs_mul(M,[qi(x) for x in M]);a=ss_add(q,ss_scale(ss_one(),-1))
    p=ss_one();r=ss_one();coef=F(1)
    for k in range(1,DEP+1):
        p=qs_mul(p,a);coef*=F(-1,2)-(k-1);coef/=k
        r=ss_add(r,ss_scale(p,coef))
    return qs_mul(M,r)
for _ in range(300):
    ell=[rndj() for j in range(4)]
    mu=[avg([x[k] for x in ell]) for k in range(3)]
    sq=sum(dot(x[0],x[0]) for x in ell)/len(ell)
    cu=avg([sc(x[0],dot(x[0],x[0])) for x in ell])
    log3=add(mu[2],sc(cu,F(-1,6)),sc(mu[0],sq/2),sc(mu[0],-dot(mu[0],mu[0])/3))
    M=ss_scale([sumq(q[k] for q in map(qexp,ell)) for k in range(DEP+1)],F(1,len(ell)))
    Q=normalize(M);qj=jet(qlog(Q))
    assert qj==(mu[0],mu[1],log3)
    assert Q[3][1:]==add(log3,sc(mu[0],-dot(mu[0],mu[0])/6))
    # Physical coarse B and relative Q inverse. The log through cubic
    # determines chord scalar at degree4 even though log4 is omitted.
    B=rndv();b=(B,Z,Z)
    rel=qs_mul(qexp(b),[qi(x) for x in Q])
    j=bch(b,nj(qj))
    assert jet(qlog(rel))==j
    sn3=add(j[2],sc(j[0],-dot(j[0],j[0])/6))
    assert rel[3][1:]==sn3
    p4=dot(j[0],j[2])+dot(j[1],j[1])/2-dot(j[0],j[0])**2/24
    assert -rel[4][0]==p4
    assert dot(j[0],sn3)+dot(j[1],j[1])/2+dot(j[0],j[0])**2/8==p4
print("PASS 800 exact BCH/inverse checks, 20 full matched-pair stationarity cases, 1800 normalized log/sine and chord-quartic identities")
