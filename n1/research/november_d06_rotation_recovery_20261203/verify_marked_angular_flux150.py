#!/usr/bin/env python3
"""Exact finite checks, not an interacting Wilson simulation or analytic proof."""
from fractions import Fraction as Q
from itertools import product, permutations
from hashlib import sha1
from pathlib import Path
import sys

def blob(p):
    b=p.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

pins={
"compressed_gibbs_heatbath.md":"69cec95f49d52927e6a12e564e7cd27e2de68d43",
"collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
"clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
"actual_variance_endpoint.md":"fe2de8ad9142b770af4af3c92f6054351554e8e0",
"native_stress_candidate111.md":"4bdf72ddcc85b10cab6873270fa63bec573754a5",
"native_angular_deformation.md":"f38e7df6f5869f622a0190f06e64ad4963336f31",
}
donor="c0622959cf28b586e86b71bf18abdea4ca146998"
if len(sys.argv)>1:
    p=Path(sys.argv[1])
    for name,hash_ in pins.items(): assert blob(p/name)==hash_,name
    if len(sys.argv)>2: p2=Path(sys.argv[2])
    else:
        p2=p/"covariant_translation_stress_dec09.md"
        if not p2.exists(): p2=p.parent/"overlap_adjoint_20261205"/"covariant_translation_stress_dec09.md"
    assert blob(p2)==donor,p2
    print("exact source pins: 7")

def mat(n,f): return tuple(tuple(Q(f(i,j)) for j in range(n)) for i in range(n))
def add(a,b): return mat(len(a),lambda i,j:a[i][j]+b[i][j])
def neg(a): return mat(len(a),lambda i,j:-a[i][j])
def mul(a,b): return mat(len(a),lambda i,j:sum(a[i][k]*b[k][j] for k in range(len(a))))
def tr(a): return sum(a[i][i] for i in range(len(a)))
def com(a,b): return add(mul(a,b),neg(mul(b,a)))
def power(a,n):
    b=mat(len(a),lambda i,j:i==j)
    for _ in range(n): b=mul(b,a)
    return b
def jet(h,m,k):
    return Q(k,4)*tr(mul(power(h,k-1),m))
def mixed(h,m,p,k):
    return Q(k,4)*sum(tr(mul(mul(mul(power(h,i),m),power(h,k-2-i)),p)) for i in range(k-1))
# Rational gamma5-Hermitian finite matrix test, noncommuting, including singular H.
# Two site labels across two spin sectors; A acts on site variables and commutes gamma5.
gam=mat(4,lambda i,j:(1 if i<2 else -1) if i==j else 0)
count=0
for l,s,t in product(range(-2,3),repeat=3):
    H=mat(4,lambda i,j:(i-1+l if i==j else (i+j+l)%3-1)*s + (t if i+j==3 else 0))
    YH=mat(4,lambda i,j: (i+j)%2-1+t if i!=j else l-i)
    A=mat(4,lambda i,j:(t+1 if j==i+1 and i%2==0 else -(t+1) if i==j+1 and j%2==0 else 0))
    assert mul(A,gam)==mul(gam,A)
    assert A==mat(4,lambda i,j:-A[j][i])
    D=mul(gam,H); YD=mul(gam,YH)
    L=add(YD,com(D,A)); HL=mul(gam,L)
    for site in (0,1):
        P=mat(4,lambda i,j:int(i==j and i%2==site)); HP=mul(gam,P)
        HC=mul(gam,com(P,A))
        for k in (2,4,6):
            assert jet(H,HL,k)==jet(H,YH,k)
            assert mixed(H,HL,HP,k)+jet(H,HC,k)==mixed(H,YH,HP,k)
            count+=1
print("exact noncommuting compatible trace-jet identities:",count)
# Verify own-axis nearest and sixth-order shifts for actual periodic-grid tests,
# including support wrap, factorization and weighted shift transfer.
D={-1:Q(-1,2),1:Q(1,2)}
P={-2:Q(1,30),-1:Q(-3,10),0:Q(23,15),1:Q(-3,10),2:Q(1,30)}
D6={-3:Q(-1,60),-2:Q(3,20),-1:Q(-3,4),1:Q(3,4),2:Q(-3,20),3:Q(1,60)}
def sh(x,l,i):return sum(c*x[(i+j)%len(x)] for j,c in l.items())
assert [sum(c*j**k for j,c in D6.items()) for k in range(7)]==[0,1,0,0,0,0,0]
for j in range(-3,4):
    assert sum(x*y for k,x in P.items() for m,y in D.items() if k+m==j)==D6.get(j,0)
ncheck=0
for n,a,b in product(range(8,21),range(-3,4),range(-3,4)):
    x=[Q((i*i+a*i+b)%13-4,7) for i in range(n)]
    y=[Q((i*i*i+b*i+a)%17-5,5) for i in range(n)]
    dx=[sh(x,D,i) for i in range(n)]
    assert all(sh(dx,P,i)==sh(x,D6,i) for i in range(n))
    assert sum(x[i]*sh(y,D6,i) for i in range(n)) == -sum(sh(x,D6,i)*y[i] for i in range(n))
    g=[Q((i*i+b)%11-1,3) for i in range(n)]
    bond=[(x[i]+x[(i+1)%n])/2-g[i] for i in range(n)]
    assert all(dx[i]==bond[i]-bond[(i-1)%n]+g[i]-g[(i-1)%n] for i in range(n))
    ncheck+=n
print("exact periodic stencil and bond checks:",ncheck)
# Proper hypercube orbit moments: all degree <=3 multiindex moments at each test point.
def parity(p): return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
G=[(p,s) for p in permutations(range(4)) for s in product((-1,1),repeat=4) if parity(p)*s[0]*s[1]*s[2]*s[3]==1]
assert len(G)==192
cnt=0
for x in [(1,2,3,4),(0,0,1,-2),(-2,3,0,5)]:
    X=[tuple(s[i]*x[p[i]] for i in range(4)) for p,s in G]
    for e in product(range(4),repeat=4):
        if sum(e)>3: continue
        def mon(y):return Q(1)*prod_int(y[i]**e[i] for i in range(4))
        def prod_int(L):
            r=1
            for z in L:r*=z
            return r
        val=sum(map(mon,X))/len(X)
        exp=1 if sum(e)==0 else Q(sum(z*z for z in x),4) if 2 in e and sum(e)==2 else 0
        assert val==exp,(x,e,val,exp)
        cnt+=1
print("proper-hypercube polynomial orbit identities:",cnt)
