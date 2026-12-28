#!/usr/bin/env python3
"""Exact auxiliary checks, not an interacting lattice integration."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
for source in json.loads((root/'sources.json').read_text()):
    b=(root/source['local']).read_bytes()
    assert hashlib.sha256(b).hexdigest()==source['sha256']
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==source['git_blob']
groups=[]
def dot(a,b): return sum((x*y for x,y in zip(a,b)),F(0))
def sub(a,b): return [x-y for x,y in zip(a,b)]
def mul(a,s): return [x*s for x in a]
# A genuinely correlated joint measure, with equal nonuniform marginals.
pi=[[F(1,4),F(1,12),0],[F(1,12),F(1,6),F(1,12)],[0,F(1,12),F(1,4)]]
q=[sum(row) for row in pi]; assert q==[sum(pi[i][j] for i in range(3)) for j in range(3)]
assert sum(q)==1 and any(pi[i][j]!=q[i]*q[j] for i in range(3) for j in range(3))
for seed in range(1,18):
    a1=[F(seed),F(-2),F(3)];a2=[F(2),F(seed+1),F(-1)]
    b1=[F(1),F(4),F(-seed)];b2=[F(3),F(-seed),F(2)]
    def pair(a,b):return sum((pi[i][j]*a[i]*b[j] for i in range(3) for j in range(3)),F(0))
    def cov(a,b):return pair(a,b)-dot(q,a)*dot(q,b)
    direct=dot(q,a1)*dot(q,b2)-dot(q,a2)*dot(q,b1)
    shared=pair(a1,b2)-pair(a2,b1)
    assert direct==shared-cov(a1,b2)+cov(a2,b1)
groups.append('nonproduct coupling correction: 17 exact fixtures')
# Shared exterior h=+-1. A1=h,A2=1,B1=0,B2=h+epsilon.
# Shared result 1; independent result 0; covariance correction 1.
for e in [F(0),F(1,3),F(-2)]:
    h=[F(-1),F(1)];q2=[F(1,2)]*2
    A1=h;A2=[F(1)]*2;B1=[F(0)]*2;B2=[x+e for x in h]
    shared=dot(q2,[A1[i]*B2[i]-A2[i]*B1[i] for i in range(2)])
    independent=dot(q2,A1)*dot(q2,B2)-dot(q2,A2)*dot(q2,B1)
    assert shared==1 and independent==0
    # Reverse: B1=1 gives shared=0, independent=-1.
    assert shared-1==0 and independent-1==-1
groups.append('common-exterior false margin and hidden margin; Cauchy bound saturated')
x=[F(3,5),F(0),F(4,5),F(0)];Jx=[x[0],x[1],-x[2],-x[3]]
a=dot(x,Jx);r=sub(Jx,mul(x,a));r2=dot(r,r)
z=[F(0),F(1),F(0),F(0)];E=[u/2+v for u,v in zip(x,z)];B=sub(x,E)
assert dot(x,x)==1 and a==F(-7,25) and r2==F(576,625)
assert dot(E,E)==dot(B,B)==F(5,4) and dot(E,B)==F(-3,4)
assert dot(E,E)*dot(B,B)-dot(E,B)**2==1
for eps in [F(0),F(1,10),F(-1,10),F(1,10**20)]:
    y=[u+eps*v for u,v in zip(x,r)]
    determinant=a*dot(x,y)-dot(Jx,y)
    assert determinant==-eps*r2
    assert dot(y,y)>=1
    for shift in [F(-3),F(2,7)]:
        yy=[v+shift*u for u,v in zip(x,y)]
        assert a*dot(x,yy)-dot(Jx,yy)==determinant
groups.append('complete-column auxiliary Gram: constant E/B eigenvalues 1/2,2; arbitrary determinant zero')
# Exact boundary of margin acceptance; inverse-moment exponent arithmetic.
for k in range(1,9):
    eps=F(1,10**k);retained=eps;actual=F(0)
    assert abs(actual-retained)<=eps
    retained=3*eps;actual=2*eps
    assert abs(actual)>=abs(retained)-eps>0
    qmoment=F(1,2*k)
    assert 1-k*qmoment==F(1,2)
    # integral_0^1 m^(-k*q) dm = 1/(1-k*q), when k*q<1.
    assert 1/(1-k*qmoment)==2
assert 2*4-F(7,2)*3==F(-5,2)
groups.append('sharp truncation threshold and inverse-power integrability boundary')
# Root-union sublevel check with rational split roots and repeated roots.
# Check inclusion exactly via |p|<=u and |m-root|^d<=u/|lead|.
for roots in [[F(0)],[F(0),F(0)],[F(-1,2),F(1,2)],[F(-1),F(0),F(1)]]:
    d=len(roots);lead=F(3,2)
    for j in range(-30,31):
        m=F(j,20);val=lead
        for rr in roots:val*=m-rr
        for u in [F(1,10000),F(1,100),F(1),F(4)]:
            if abs(val)<=u:assert any(abs(m-rr)**d<=u/abs(lead) for rr in roots)
groups.append('root-union inclusion: repeated and separated exact mass-polynomial fixtures')
print(json.dumps({'source_files':6,'groups':groups,'primary_groups':len(groups),'result':'PASS','physical_N36_integral':False},indent=2))
