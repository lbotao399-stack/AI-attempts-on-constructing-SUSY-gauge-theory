"""Exact finite-stencil, signed-bilinear and actual flat Wilson-AP vertex replay."""
from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(111)

# Full site arrays on a periodic independent-direction torus, not just symbols.
N=3
xx=list(product(range(N),repeat=4))
def tau(x,j,s): return tuple((v+s)%N if j==i else v for i,v in enumerate(x))
def op(f,j,u,v,w):
    return {x:u*f[tau(x,j,1)]+v*f[x]+w*f[tau(x,j,-1)] for x in xx}
def av(f,j):return op(f,j,F(1,2),F(1,2),0)
def back(f,j):return op(f,j,0,1,-1)
def cen(f,j):return op(f,j,F(1,2),0,F(-1,2))
def prodavg(f,js):
    for j in js:f=av(f,j)
    return f
I=range(4)
U={(i,j):{x:r.randrange(-5,6) for x in xx} for i in I for j in I}
V={(i,j):prodavg(U[i,j],(k for k in I if k!=i)) for i in I for j in I}
def plus(fs):
    fs=list(fs);return {x:sum(f[x] for f in fs) for x in xx}
Ev={j:prodavg(plus(back(U[i,j],i) for i in I),I) for j in I}
assert all(Ev[j]==plus(cen(V[i,j],i) for i in I) for j in I)
S={(i,j):{x:(V[i,j][x]+V[j,i][x])/2 for x in xx} for i in I for j in I}
assert plus(cen(Ev[j],j) for j in I)==plus(cen(cen(S[i,j],i),j) for i in I for j in I)
G={(i,j):U[min(i,j),max(i,j)] for i in I for j in I}
assert all(prodavg(av(G[i,j],i),(k for k in I if k!=i))==prodavg(G[j,i],I)
           for i in I for j in I)
# Donor account algebra, signed norm not used. Covectors arbitrary; p_i not inverted.
def dot(u,v):return sum((-1)**j*u[j]*v[j] for j in range(len(u)))
def account(x,y,p):
    w=[p*a+b for a,b in zip(x,y)];return dot(y,y)==p*p*dot(x,x)+dot(w,y)-p*dot(w,x)
for p in [0,F(3,7),-2,1]:
    x,y,z=([r.randrange(-9,10) for _ in range(8)] for a in range(3))
    assert account(x,y,p) and account(y,z,p)
print("Exact 4D recentering, gauge symmetry, double divergence and signed BL/CL accounts: PASS")

# 73=1 mod 72: exact specialization of 72nd-root cyclotomic free AP Fourier/Clifford
# identities. The inequation is also established in C by the explicit radical in the note.
q=73; omega=next(w for w in range(2,q) if pow(w,36,q)!=1 and pow(w,24,q)!=1)
assert pow(omega,72,q)==1
ii=pow(omega,18,q);assert ii*ii%q==q-1
def add(a,b):return [[(v+w)%q for v,w in zip(ra,rb)] for ra,rb in zip(a,b)]
def sc(c,a):return [[(c*v)%q for v in row] for row in a]
def mul(a,b):return [[sum(a[i][k]*b[k][j] for k in range(len(b)))%q for j in range(len(b[0]))] for i in range(len(a))]
def kron(a,b):return [[u*v%q for u in ar for v in br] for ar in a for br in b]
def tr(a):return sum(a[j][j] for j in range(len(a)))%q
E=[[1,0],[0,1]];X=[[0,1],[1,0]];Y=[[0,-ii],[ii,0]];Z=[[1,0],[0,-1]]
gam=[kron(X,X),kron(X,Y),kron(X,Z),kron(Y,E)]
one=kron(E,E);zero=sc(0,one)
for a,b in product(I,repeat=2):
    assert add(mul(gam[a],gam[b]),mul(gam[b],gam[a]))==sc(2*(a==b),one)
def trig(n):
    z=pow(omega,n,q);iz=pow(z,-1,q);return ((z-iz)*pow(2*ii,-1,q)%q,(z+iz)*pow(2,-1,q)%q)
# L=36: spatial π/2,π/3,0; temporal AP π/36.
s,c=zip(*(trig(n) for n in [18,12,0,1]))
slash=zero
for a in I:slash=add(slash,sc(s[a],gam[a]))
m=-pow(7,-1,q)
D=add(sc(m+sum(1-ci for ci in c),one),sc(ii,slash))
def Vvertex(a,b):
    return sc(s[b],add(sc(s[a],one),sc(ii*c[a],gam[a])))
anti=add(Vvertex(0,1),sc(-1,Vvertex(1,0)))
assert tr(mul(slash,anti))==4*ii*s[0]*s[1]*(c[0]-c[1])%q!=0
assert mul(D,slash)==mul(slash,D)
for _ in range(10):
    k=[[r.randrange(q) for _ in I] for __ in I]
    assert tr(mul(slash,add(mul(D,k),sc(-1,mul(k,D)))))==0
print("Flat original Wilson AP kinetic (31) antisymmetric free-vertex obstruction: PASS")

# All-field noncommuting kinetic part of (7) on a constant adjoint-link Bloch
# block of the same AP torus. F-difference terms remain on both sides by name.
col=[[[1,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,1,0],[-1,0,0]],
     [[0,-1,0],[1,0,0],[0,0,1]],[[1,0,0],[0,-1,0],[0,0,-1]]]
id3=[[int(i==j) for j in range(3)] for i in range(3)]
gg=[kron(x,id3) for x in gam]; ee=kron(one,id3)
ss=[pow(omega,n,q) for n in [18,12,0,1]]
T=[kron(one,sc(a,b)) for a,b in zip(ss,col)]
Tb=[kron(one,sc(pow(a,-1,q),list(zip(*b)))) for a,b in zip(ss,col)]
def antiC(x,y):return add(mul(x,y),mul(y,x))
def comm(x,y):return add(mul(x,y),sc(-1,mul(y,x)))
def diff(x,y):return add(x,sc(-1,y))
half=pow(2,-1,q)
cm=[sc(half,add(x,y)) for x,y in zip(T,Tb)]
nm=[sc(half,diff(x,y)) for x,y in zip(T,Tb)]
wm=[diff(ee,x) for x in cm];bb=[diff(mul(g,c),n) for g,c,n in zip(gg,cm,nm)]
dd=sc(m+4,ee)
for a in I:dd=add(dd,diff(mul(gg[a],nm[a]),cm[a]))
assert mul(T[0],T[1])!=mul(T[1],T[0])
for a,b in product(I,repeat=2):
    if a==b:continue
    sig=sc(half,mul(gg[a],gg[b]))
    old=sc(half,diff(antiC(bb[a],nm[b]),antiC(bb[b],nm[a])))
    rem=sc(half,diff(mul(gg[b],antiC(wm[b],nm[a])),mul(gg[a],antiC(wm[a],nm[b]))))
    assert old==add(comm(sig,dd),rem)
print("Noncommuting compact SO(3) AP Bloch-block spin EOM plus Wilson shear remainder: PASS")

# Nonzero insertion momentum f=e^{ikx}; check both ends of each smeared μ-hop
# on the noncommuting Bloch block p -> p+k for the kinetic portion of (8).
# The Fop(g) difference appears identically on both sides and is not sampled.
kph=[pow(omega,n,q) for n in [2,8,10,4]]  # even indices: periodic even marks
Tp=[sc(h,t) for h,t in zip(kph,T)]; Tbp=[sc(pow(h,-1,q),t) for h,t in zip(kph,Tb)]
cmp=[sc(half,add(x,y)) for x,y in zip(Tp,Tbp)]
nmp=[sc(half,diff(x,y)) for x,y in zip(Tp,Tbp)]
bbp=[diff(mul(g,c),n) for g,c,n in zip(gg,cmp,nmp)]
ddp=sc(m+4,ee)
for j in I:ddp=add(ddp,diff(mul(gg[j],nmp[j]),cmp[j]))
def avg(x,y):return sc(half,add(x,y))
def smac(left,bp,b):return add(mul(left,b),mul(bp,left))
def smcomm(left,bp,b):return diff(mul(left,b),mul(bp,left))
gs=[1 for _ in I]
for j in I:
    for h in I:
        if h!=j:gs[j]=gs[j]*(1+pow(kph[h],-1,q))*half%q
bg=[sc(gs[j],diff(mul(avg(ee,gg[j]),Tbp[j]),mul(sc(half,diff(ee,gg[j])),T[j]))) for j in I]
ls=[diff(bg[j],avg(bb[j],bbp[j])) for j in I]
for a,b in product(I,repeat=2):
    if a==b:continue
    sig=sc(half,mul(gg[a],gg[b]))
    h1=sc(half,diff(antiC(bb[a],nm[b]),antiC(bb[b],nm[a])))
    h1p=sc(half,diff(antiC(bbp[a],nmp[b]),antiC(bbp[b],nmp[a])))
    rem=avg(diff(h1,comm(sig,dd)),diff(h1p,comm(sig,ddp)))
    lhs=sc(half,diff(smac(bg[a],nmp[b],nm[b]),smac(bg[b],nmp[a],nm[a])))
    err=sc(-half,antiC(sig,diff(dd,ddp)))
    def term(a,b):
        # [B,[f,∇]](p+k,p): B(p+k) C − C B(p)
        dn=diff(nm[b],nmp[b])
        return add(sc(half,smac(ls[a],nmp[b],nm[b])),
                   sc(half**2,diff(mul(bbp[a],dn),mul(dn,bb[a]))))
    err=add(err,diff(term(a,b),term(b,a)))
    rhs=add(add(smcomm(sig,ddp,dd),rem),err)
    assert lhs==rhs
print("Nonzero-transfer p→p+k spin-EOM smearing and all kinetic endpoint remainders: PASS")
