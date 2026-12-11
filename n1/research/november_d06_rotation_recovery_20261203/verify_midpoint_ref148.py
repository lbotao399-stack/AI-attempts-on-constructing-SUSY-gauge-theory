"""Exact independent torus, twisted Wilson-stencil algebra, transpose and fourth-orbit guards."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
from random import Random
from sys import argv
r=Random(64817)
def blob(path):
    raw=Path(path).read_bytes();return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def find(rel,name):
    return Path(argv[1])/name if len(argv)>1 else next(Path(rel).rglob(name))
assert blob(find('r146_packet','hessian_curl146.md'))=='412644792fbfac8be6261f400ff0116c4184d62a'
assert blob(find('r147_packet','explicit_contact147.md'))=='945b64549efb7bda36b931f7402ac250882a6dc6'
assert blob(find('r142_hodge','hodge_static142.md'))=='8c3c379bef44cd5e3f5e801d45583a260f5b7e80'
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mul(x,s):return tuple(s*a for a in x)
def short(x,n):return tuple((a+n//2)%n-n//2 for a in x)
def tor(x,n):return tuple(a%n for a in x)
def mid(a,b,c):return a*b*b*c*F(1,2)
def raw(A,B,c):return A*B*B*c*F(1,2)+(A*B*F(1,2)-B*B*F(1,4))*c*c
def rem(A,B,c):return (-A*F(1,8)+B*F(1,4))*c**3+c**4*F(1,16)
def proj(a,b,e,c):
    return 6*sum(i*j*k*l for i,j,k,l in zip(a,b,e,c))-(dot(a,b)*dot(e,c)+dot(a,e)*dot(b,c)+dot(a,c)*dot(b,e))
axes=[tuple(2*int(i==j) for i in range(4)) for j in range(4)]
diags=list(product((-1,1),repeat=4))
def orbit(f):
    return sum(f(d) for d in axes)*F(1,4)-sum(f(d) for d in diags)*F(1,16)
wraps=hits=0
for i in range(200):
    n=(31,32,45,46)[i%4]; pick=lambda:tuple(r.randrange(-2,3) for _ in range(4))
    x=tuple(r.randrange(n) for _ in range(4)); dx=pick(); AA=pick(); BB=pick()
    y=tor(add(x,dx),n);u=tor(add(x,AA),n);v=tor(add(y,BB),n)
    c=short(sub(y,x),n);L=short(sub(u,x),n);R=short(sub(v,y),n)
    a=sub(L,mul(c,F(1,2))); b=add(R,mul(c,F(1,2)))
    assert sub(b,a)==short(sub(v,u),n)
    wraps+=int(c!=sub(y,x) or L!=sub(u,x) or R!=sub(v,y))
    for d in axes+diags:
        A,B,C=dot(L,d),dot(R,d),dot(c,d); aa,bb=dot(a,d),dot(b,d)
        assert raw(A,B,C)-mid(aa,bb,C)==rem(A,B,C)
        assert (mid(aa,bb,C)+mid(bb,aa,-C))*F(1,2)==aa*bb*(bb-aa)*C*F(1,4)
        hits+=1
    assert orbit(lambda d:dot(a,d)*dot(b,d)*dot(sub(b,a),d)*dot(c,d))==proj(a,b,sub(b,a),c)
# Full finite directional coherent-field contraction. Arithmetic in Q[i] packed as real and imaginary parts.
def zmul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def bil(u,J,v):
    out=(0,0)
    for i,j in product(range(2),repeat=2):
        out=add(out,mul(zmul(u[i],v[j]),J[i][j]))
    return out
coinc=((0,0),(0,0)); total=(0,0);target=(0,0);diag=(0,0);wrong=(0,0)
def mat():return [[r.randrange(-3,4) for _ in range(2)] for _ in range(2)]
fields={p:[(r.randrange(-3,4),r.randrange(-3,4)) for _ in range(2)] for p in product(range(-2,3),range(4))}
J={}
for x in range(4):
    for y in range(x+1,4):
        J[x,y]=mat();J[y,x]=list(zip(*J[x,y]))
for (x,y),j in J.items():
    for u,v in product(range(-2,3),repeat=2):
        c=y-x;A=u-x;B=v-y; a=A-F(c,2);b=B+F(c,2)
        h=bil(fields[u,x],j,fields[v,y])
        total=add(total,mul(h,raw(A,B,c)-rem(A,B,c)))
        target=add(target,mul(h,a*b*(b-a)*c*F(1,4)))
        if u==v:diag=add(diag,mul(h,mid(a,b,c)))
        vwrong=[(re,-im) for re,im in fields[u,x]]
        wrong=add(wrong,mul(bil(vwrong,j,fields[v,y]),mid(a,b,c)))
assert total==target and target[1]!=0 and diag==(0,0) and wrong!=target
assert wraps and F(-9)-F(15,32)+6+2+F(15,16)==-F(17,32)
print(f'PASS 3 immutable source blobs; {hits} exact orientation/torus pairs ({wraps} boundary-crossing samples); 200 exact orbit contractions; 300 coherent two-color complex source pairs with REAL TRANSPOSE; true={total}, wrong-adjoint={wrong}.')
def phi(d,s):return d*(s**3*F(1,3)+d*s*s*F(1,2))
lo=range(4); sols=range(-2,3); groups=0
for u,v in product(sols,repeat=2):
    delta=v-u; check=(0,0); remote=(0,0); direct=(0,0); diff1=(0,0); diff2=(0,0)
    for x,y in J:
        c=y-x;a=u-F(x+y,2);b=v-F(x+y,2)
        h=bil(fields[u,x],J[x,y],fields[v,y])
        assert phi(delta,u-x)-phi(delta,u-y)==delta*c*(a*b+c*c*F(1,12))
        for e in (v-y,u-x):
            assert phi(delta,e-delta)==delta**4*F(1,6)-delta**2*e**2*F(1,2)+delta*e**3*F(1,3)
        direct=add(direct,mul(h,a*b*delta*c*F(1,4)))
        check=add(check,mul(h,(phi(delta,u-x)-phi(delta,u-y))*F(1,4)))
        remote=add(remote,mul(h,delta*c**3*F(1,48)))
        # endpoint order [P,H]: diagonal real rough-kinetic-in-space (not necessarily scalar in color)
        # and complex time ζ cancel exactly on the paired real transpose.
        diff1=add(diff1,mul(h,phi(delta,u-x)*F(1,4)))
        diff2=add(diff2,mul(h,phi(delta,u-y)*F(1,4)))
    assert check==sub(diff1,diff2) and direct==sub(check,remote)
    groups+=1
print(f'PASS {groups} separately verified genuine ordered endpoint commutators (300 directed color terms); both compact endpoint polynomials matched.')
