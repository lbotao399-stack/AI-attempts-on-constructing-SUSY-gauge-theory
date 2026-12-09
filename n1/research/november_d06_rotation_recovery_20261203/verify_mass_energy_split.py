"""R92 finite rational checks, not an interacting-measure or continuum proof."""
from fractions import Fraction as F
from itertools import product, combinations

def rows(n, f):
    return [[f(i,j) for j in range(n)] for i in range(n)]
def eye(n):
    return rows(n, lambda i,j: F(i==j))
def scale(k,a):
    return [[k*v for v in r] for r in a]
def add(*a):
    return [[sum(t) for t in zip(*r)] for r in zip(*a)]
def sub(a,b):
    return add(a,scale(-1,b))
def tr(a):
    return list(map(list,zip(*a)))
def mul(a,b):
    bt=tr(b)
    return [[sum((x*y for x,y in zip(r,c) if x and y),F(0)) for c in bt] for r in a]
def comm(a,b):
    return sub(mul(a,b),mul(b,a))
def inv(a):
    n=len(a)
    u=[list(map(F,r))+e for r,e in zip(a,eye(n))]
    for i in range(n):
        k=next(k for k in range(i,n) if u[k][i])
        u[i],u[k]=u[k],u[i]
        u[i]=[x/u[i][i] for x in u[i]]
        for k in range(n):
            if i!=k and (v:=u[k][i]):
                u[k]=[x-v*y for x,y in zip(u[k],u[i])]
    return [r[n:] for r in u]
def local(a,x):
    return sum(a[4*x+i][4*x+i] for i in range(4))

# Frustrated Z2 links on a 2x2 torus, four real spin components.
# This finite Clifford sign test is not an SU(2)-adjoint production field.
n=16
I=eye(n)
def site(i): return i//4
def flip(s,d): return s ^ (1<<d)
def link(x,d): return -1 if (x,d) in {(0,0),(2,1)} else 1
def shift(d):
    return rows(n,lambda i,j: F(link(site(i),d) if
                site(j)==flip(site(i),d) and i%4==j%4 else 0))
def gamma(d):
    return rows(n,lambda i,j: F((1 if d==0 or i%4<2 else -1)
                                if j==i^(2 if d==0 else 1) else 0))
T=[shift(d) for d in range(2)]
G=[gamma(d) for d in range(2)]
G5=rows(n,lambda i,j:F((1 if (i%4).bit_count()%2==0 else -1) if i==j else 0))
W=add(*[sub(I,scale(F(1,2),add(t,tr(t)))) for t in T])
K=add(*[scale(F(1,2),mul(g,sub(t,tr(t)))) for t,g in zip(T,G)])
m=F(-1,3)
D=add(scale(m,I),W,K)
Q=mul(tr(D),D)
assert mul(mul(G5,D),G5)==tr(D)
assert sub(Q,mul(D,tr(D)))==scale(2,comm(W,K)) and any(map(any,comm(W,K)))
pol=sub(I,scale(F(1,64),Q))
M=scale(F(1,64),add(I,pol,mul(pol,pol)))
rho=[local(M,x) for x in range(4)]
b,j={},{}
for x,d in product(range(4),range(2)):
    y=flip(x,d)
    t=local(mul(T[d],M),x)
    b[x,d]=rho[x]+rho[y]-2*t
    j[x,d]=local(mul(mul(G[d],T[d]),M),x)
    assert b[x,d]>=0 and (rho[x]-rho[y])**2<=2*(rho[x]+rho[y])*b[x,d]
for x in range(4):
    edge=sum(b[x,d]+b[flip(x,d),d] for d in range(2))
    lap=sum(2*(rho[flip(x,d)]-rho[x]) for d in range(2))
    div=sum(j[x,d]-j[flip(x,d),d] for d in range(2))
    assert local(add(mul(W,M),mul(M,W)),x)==(edge-lap)/2
    assert local(comm(K,M),x)==div
    assert local(add(mul(D,M),mul(M,tr(D))),x)/4==m*rho[x]/2+(edge-lap)/8+div/4
delta2=F(2,9)
A=inv(add(Q,scale(delta2,I)))
B=inv(add(mul(D,tr(D)),scale(delta2,I)))
assert mul(mul(G5,A),G5)==B
assert sub(A,B)==scale(-2,mul(mul(A,comm(W,K)),B))
for x in range(4):
    assert 2*local(comm(K,A),x)==local(comm(K,sub(A,B)),x)
print("PASS: exact noncommuting Clifford-Wilson model, local Wilson/kinetic traces, density gradient, chirality and nonzero resolvent difference")

for k in range(1,12):
    C,u=F(k+2,k),F(k,7)
    t=u/(2*C)
    assert u*u*t-u*C*t*t+C*C*t**3/3==7*u**3/(24*C)
    s=F(1,2**k); d=F(1,27); q=s*s*F(3,2)
    w=1/q-1/(q+d*d)
    assert w==d*d/(q*(q+d*d)) and 0<w<=min(1,d*d/(s*s))/(s*s)
# Finite spectral layer-cake identity with a projection not commuting with H.
e=[F(0),F(1,4),F(4,3),F(2)]
diag=[F(1,9),F(4,9),F(4,9),F(0)] # rank-one (1,2,2,0)/3
assert sum(diag)==1
assert sum(x*y for x,y in zip(e,diag))==sum((b-a)*sum(v for l,v in zip(e,diag) if l>=b) for a,b in zip(e,e[1:]))
assert F(15,16)-F(3,2)==-F(9,16)
assert F(1,2)/(8+2*F(1,2))==F(1,18)
# Mixed Bessel on four-point centered orthogonal characters, one zero eigenvalue.
vs=[[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]
q=[2,-3,0]; r=[1,4,-2]
for h in range(4):
    assert all(v[h] in {-1,1} for v in vs)
cross=[sum(a*b*v[h] for a,b,v in zip(q,r,vs)) for h in range(4)]
assert sum(x*x for x in cross)==4*sum((a*b)**2 for a,b in zip(q,r))
assert sum(x*x for x in cross)<=4*max(a*a for a in q)*sum(b*b for b in r)
print("PASS: layer primitive, spectral layer cake, positive band weights, fractional exponents, centered mixed Bessel")

# Full 4d periodic incidence, site averaging, and signed nonzero Fourier modes.
L=4
sites=list(product(range(L),repeat=4))
planes=list(combinations(range(4),2))
def step(x,ds):
    return tuple((v+ds.get(i,0))%L for i,v in enumerate(x))
def pla(x,p):
    return F((sum((v+1)**(i+1) for i,v in enumerate(x))+p[0]+3*p[1])%19,11)
cube={x:sum(pla(step(x,dict(zip((d for d in range(4) if d not in p),eps))),p)
              for p in planes for eps in product((0,1),repeat=2))/4 for x in sites}
center={x:sum(cube[step(x,dict(enumerate(eps)))] for eps in product((0,-1),repeat=4))/16 for x in sites}
assert sum(center.values())==sum(cube.values())==sum(pla(x,p) for x in sites for p in planes)
for h in sites:
    # Gaussian rational pair Fourier; transfer averaging multiplies by product (1+exp(-ik))/2.
    def spec(f):
        v=[sum(f[x] for x in sites if sum(a*b for a,b in zip(h,x))%4==k) for k in range(4)]
        return v[0]-v[2],v[1]-v[3]
    c,z=spec(cube),spec(center)
    for hi in h:
        a,b=c
        c=(((2*a,2*b),(a-b,a+b),(0*a,0*b),(a+b,b-a))[hi])
        c=tuple(i/2 for i in c)
    assert z==c
# A centered symmetric marked slab: B = raw - <raw> T and Tr(T^(N-1) B)=0.
lam=[F(2,3),F(3,5)]; raw=[[1,-2],[-2,3]]; N=8
Z=sum(v**N for v in lam)
mean=sum(v**(N-1)*raw[i][i] for i,v in enumerate(lam))/Z
ins=[[raw[i][j]-(mean*lam[i] if i==j else F(0)) for j in range(2)] for i in range(2)]
assert sum(v**(N-1)*ins[i][i] for i,v in enumerate(lam))==0
lag=[sum(lam[i]**(N-t-1)*lam[j]**(t-1)*ins[i][j]**2
         for i,j in product(range(2),repeat=2))/Z for t in range(1,N)]
assert all(x>=0 for x in lag) and lag==lag[::-1]
# Pressure Hessian at beta=0 in a toy 3-atom signed ensemble:
# dZ = -sum E*w and ddZ = sum E²*w; no positivity assumed.
energies=[2,4,5]; weights=[F(2),F(-1),F(1,2)]
z=sum(weights); dz=-sum(e*w for e,w in zip(energies,weights))
ddz=sum(e*e*w for e,w in zip(energies,weights))
assert ddz/z-(dz/z)**2==sum(w*(e+dz/z)**2 for e,w in zip(energies,weights))/z
print("PASS: 4d cube/site conservation, 256 exact Fourier multipliers, centered symmetric transfer lag pairs and finite signed pressure derivative")

# Genuine singular projection for a separate 4-dimensional Hermitian example.
# U = I - 2 vvᵀ/||v||², H = U diag(-1,1,3,4) Uᵀ; the band has
# singular value exactly one. Z is a non-H-commuting contraction on that band.
v=[1,2,3,4]
U=sub(eye(4),rows(4,lambda i,j:F(2*v[i]*v[j],sum(i*i for i in v))))
def conj(x): return mul(mul(U,x),tr(U))
H=conj(rows(4,lambda i,j: F((-1,1,3,4)[i] if i==j else 0)))
P=conj(rows(4,lambda i,j: F(i==j and i<2)))
Z=conj(rows(4,lambda i,j: F(i+j==1)))
g5=rows(4,lambda i,j:F((1 if i%2==0 else -1) if i==j else 0))
D=mul(g5,H)
assert mul(P,P)==P and mul(Z,Z)==P and any(map(any,comm(H,Z)))
assert mul(mul(D,P),tr(D))==mul(mul(g5,P),g5)
DZ=mul(D,Z)
for site_ix in [(0,1),(2,3)]:
    assert abs(sum(DZ[i][i] for i in site_ix)) <= sum(P[i][i] for i in site_ix)
assert F(3,4)*F(3,4)==F(9,16) and F(15,16)-2*F(9,16)==-F(3,16)
print("PASS: full-mark chiral singular projection and local trace bound, mixed threshold exponent")

# Rooted plaquette telescoping in an open chart of the periodic lattice. For
# signed permutation matrices the exact L1-induced norm is isometry invariant.
def qm(s):
    a,b,c,d=s
    return [[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]]
q8=[scale(sign,qm([int(i==g) for i in range(4)])) for sign in [-1,1] for g in range(4)]
def bond(x,y,d):
    return q8[(x**2+3*y*y+5*x*y+3*d+1+2*x*d)%8]
def path(steps):
    x=y=0; a=eye(4)
    for d in steps:
        a=mul(a,bond(x,y,d))
        x+=int(d==0); y+=int(d==1)
    return a
def op1(a):
    return max(sum(map(abs,c)) for c in zip(*a))
hits=0
for x,y in product(range(4),repeat=2):
    steps=[0]*x+[1]*y+[0]
    total=0
    first=path(steps)
    for j in reversed(range(y)):
        pos=x+j
        pre=steps[:pos]; a,b=pre.count(0),pre.count(1)
        xy=mul(bond(a,b,0),bond(a+1,b,1)); yx=mul(bond(a,b,1),bond(a,b+1,0))
        p=sub(mul(xy,tr(yx)),eye(4))
        before=path(steps); steps[pos:pos+2]=[0,1]; after=path(steps)
        assert op1(sub(before,after))==op1(p)
        total+=op1(p)
    hits+=int(op1(sub(first,path(steps)))>0)
    assert op1(sub(first,path(steps)))<=total
assert hits>0

# Q[z]/(z^4+1): exact AP four-site Green column. z=e^(i pi/4).
def zp(k):
    return tuple(F((-1)**((k%8)//4) if j==k%4 else 0) for j in range(4))
def za(*z): return tuple(map(sum,zip(*z)))
def zs(s,z): return tuple(s*v for v in z)
def zm(z,w):
    return za(*(zs(v*a,zp(i+j)) for i,v in enumerate(z) for j,a in enumerate(w)))
def abs2(z):
    return zm(z,za(*(zs(v,zp(-j)) for j,v in enumerate(z))))
c=1+F(-1,3)
amp=[]
for k in range(4):
    # eigenvalue c-exp(-ip); use u^4=-1.
    h=-(2*k+1)
    a=zs(1/(1+c**4),za(*(zs(c**(3-l),zp(h*l)) for l in range(4))))
    assert zm(a,za(zs(c,zp(0)),zs(-1,zp(h))))==zp(0)
    amp.append(a)
def apft(a):
    return [zs(F(1,4),za(*(zm(amp0,zp((2*k+1)*j)) for k,amp0 in enumerate(a)))) for j in range(4)]
col=apft(amp)
weighted=[zm(za(zp(2*j),zs(-1,zp(0))),col[j]) for j in range(4)]
shifted=[za(amp[(k-1)%4],zs(-1,amp[k])) for k in range(4)]
assert weighted==apft(shifted)
assert za(*map(abs2,weighted))==zs(F(1,4),za(*map(abs2,shifted)))
# Squared-denominator identity and lower bound on rational unit circles, four directions.
for cs in product([F(1),F(3,5),F(-3,5),F(-1)],repeat=4):
    u=[1-x for x in cs]; m=F(-1,3)
    q=(m+sum(u))**2+sum(1-x*x for x in cs)
    assert q==m*m+2*(1+m)*sum(u)+2*sum(x*y for x,y in combinations(u,2))
    assert q>=m*m+sum(u)
for eigen in [list(map(F,x)) for x in [(0,3,3,2),(7,0,5,0),(0,0,0,0)]]:
    assert sum(x*x for x in eigen)<=max(eigen)*sum(eigen)
assert F(1,2)-1==F(-1,2)
print("PASS: rooted noncommuting transports, true AP finite Green column Fourier-shift Parseval, 256 Wilson denominators, covariance Frobenius budget")

# Finite reversible graph analog of the IBP/Cauchy step. Does not
# verify the analytic diffusion or weighted Bochner estimate.
prob=[F(1,10),F(1,5),F(3,10),F(2,5)]
conduct=[[F(0),F(1,3),F(1,7),F(3,11)],
         [F(1,3),F(0),F(2,9),F(1,17)],
         [F(1,7),F(2,9),F(0),F(4,13)],
         [F(3,11),F(1,17),F(4,13),F(0)]]
obs=[F(1),F(4),F(5),F(-3)]
mean=sum(p*f for p,f in zip(prob,obs))
cen=[f-mean for f in obs]
Lf=[sum(c*(g-f) for c,g in zip(row,obs))/p for row,f,p in zip(conduct,obs,prob)]
v=sum(p*f*f for p,f in zip(prob,cen))
l=sum(p*f*f for p,f in zip(prob,Lf))
g=sum(conduct[i][j]*(cen[i]-cen[j])**2 for i,j in combinations(range(4),2))
assert sum(p*lf for p,lf in zip(prob,Lf))==0
assert -sum(p*f*lf for p,f,lf in zip(prob,cen,Lf))==g>0
assert v>=g*g/l
# Stationary covariance of a translated deterministic profile on Z4.
# All four momenta, including zero and Nyquist with the sine identically zero.
fixed=[F(1),F(2),F(3),F(-7)]
mean=sum(fixed)/4
fixed=[f-mean for f in fixed]
corr=[sum(fixed[j]*fixed[(j+h)%4] for j in range(4))/4 for h in range(4)]
co=[1,0,-1,0]; si=[0,1,0,-1]
for k in range(4):
    cobs=[sum(co[(k*x)%4]*fixed[(x+h)%4] for x in range(4)) for h in range(4)]
    sobs=[sum(si[(k*x)%4]*fixed[(x+h)%4] for x in range(4)) for h in range(4)]
    assert sum(cobs)==sum(sobs)==0
    # Our profiles are cos/√V and sin/√V, with √V=2.
    assert sum(f*f for f in cobs+sobs)/16==sum(co[(k*h)%4]*corr[h] for h in range(4))
print("PASS: finite reversible Stein/IBP Cauchy lower bound and real Fourier sine+cos covariance normalization (all momenta)")
