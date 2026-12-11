"""R147 exact finite replay; fixtures are algebra, never Wilson counterexamples."""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
from random import Random

here = Path(__file__).resolve().parent
root = here.parent
names = {'gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4', 'vertical_traps144.md':'014188c5e228daeebf1a093f66a024f5c2c180b7', 'trap_inverse_filter144.md':'76cda2b4b8ca17a345885f74b41152d0899f986c', 'gauge_neutral_jets145.md':'6dd861d5d6ed5cc500a8f1f56d991f064df88a90', 'hessian_curl146.md':'412644792fbfac8be6261f400ff0116c4184d62a', 'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80', 'hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51'}
dirs=[here, root/'r146_packet',root/'r144_research', root/'r144_traps',root/'r146_input/n1/research/november_d06_rotation_recovery_20261203']
for fname, digest in names.items():
    raw=next((d/fname).read_bytes() for d in dirs if (d/fname).is_file())
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==digest, fname

def tr(a): return tuple(zip(*a))
def scale(c,a): return tuple(tuple(c*x for x in r) for r in a)
def add(*a): return tuple(tuple(map(sum,zip(*r))) for r in zip(*a))
def prod(a,b):
    assert len(a[0])==len(b)
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in tr(b)) for r in a)
def m(*a):
    y=a[0]
    for x in a[1:]: y=prod(y,x)
    return y
def diag(*x): return tuple(tuple(y if i==j else 0 for j,y in enumerate(x)) for i in range(len(x)))
def dot(a): return a[0][0]
rng=Random(147)
def rand(i,j): return tuple(tuple(rng.randrange(-4,5) for _ in range(j)) for _ in range(i))
b=((1,1,0),(0,0,2)); bs=tr(b); l=m(b,bs); eye=diag(1,1); count=0
for d in (diag(F(1,2),F(1,4)),diag(0,F(1,4)),diag(0,0)):
    for _ in range(20):
        v,t=rand(2,3),rand(2,3); vs,ts=tr(v),tr(t)
        j1=add(m(bs,v),m(vs,b)); j2=add(m(bs,t),m(ts,b),m(vs,v))
        signed=add(m(j1,bs,d,v),scale(-1,j2))
        expanded=add(m(bs,v,bs,d,v),scale(-1,m(bs,t)),scale(-1,m(ts,b)),scale(-1,m(vs,add(eye,scale(-1,m(l,d))),v)))
        assert signed==expanded
        count+=1
# A Hermitian, positive-near-zero finite pencil with a truly horizontal forced
# polynomial w(k) = k e2 - k² e1, V(k)=(1,k). RHS v(k)=(H_b(k)+1)w(k)
# is independent of α because the penalty kills w(k) identically.
B=((1,0),); V=((0,1),); K1=((0,2),(2,0)); K2=diag(0,3); x=((0,),(1,));
for a in [0,1,3,F(1,5),F(10,3)]:
    j1=add(K1,scale(a,add(m(tr(B),V),m(tr(V),B))))
    j2=add(K2,scale(a,m(tr(V),V)))
    G=diag(1/F(2+a),F(1,2)); Y=m(j1,x); s=m(V,x)
    actual=dot(add(m(tr(Y),G,Y),scale(-1,m(tr(x),j2,x))))
    pure=dot(add(m(tr(x),K1,tr(B),s),scale(-1,m(tr(x),K2,x))))
    assert pure==actual==-1 and m(B,scale(-1,m(G,Y)))==scale(-1,s)
# Exact scalar Chebyshev residual and finite local inverse incl. zero/rank drop.
def ch(n,z):
    x,y=F(1),z
    for _ in range(n): x,y=y,2*z*y-x
    return x
cheb=0
for n in range(1,9):
    g=F(1,8); cap=F(5); z0=(cap+g)/(cap-g)
    for i in range(1,81):
        t=cap*i/80; z=(cap+g-2*t)/(cap-g); p=(ch(n,z)/ch(n,z0))**2; q=(1-p)/t
        assert 0<=p<=1 and 0<=q<=2*(2*n)**2/cap
        assert F(1)/t-q==p/t
        if t>=g: assert p<=1/ch(n,z0)**2
        cheb+=1
assert -9-F(15,32)+F(1,2)+4+2+F(15,16)==-F(65,32)
assert -9-F(15,32)+F(1,2)+2+2+F(15,32)+4==-F(1,2)
assert -9-F(15,32)+F(1,2)-3+4+2+F(15,32)+4==-F(3,2)
print(f'{len(names)} immutable sources; {count} non-square ordered-penalty examples including rank dropping cutoffs; 5 horizontal analytic pencil guards, each complete surviving signed contact = -1; {cheb} exact filter checks; 3 clock exponents. PASS')
