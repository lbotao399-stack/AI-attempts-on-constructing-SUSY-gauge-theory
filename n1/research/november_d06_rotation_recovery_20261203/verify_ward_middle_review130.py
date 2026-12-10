"""Independent R130 Ward review. Native Dot mathematics; no Codex.
Checks actual compact SU(2) source geometry, exact cubic jets, two-sided
relative collision and scalar reflection algebra. No analytic uniformity
claimed from finite tests.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import hashlib
HERE=Path(__file__).resolve().parent
PINS={
'ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',
'ward_gauge128.md':'55de38e35ac8f1ea633fcd4afc45dbee282cc203',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
'gauge_complete117.md':'2a6604dd1f7e613df28337978b9809bd6a825990',
'mixed_gauge117.md':'04984430350652e782844d89fe668e04fc3ed27d',
'sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
'electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
'magnetic_hard_fsum_candidate113.md':'40454a5892db045878ed0ca5d14e2d136bc2d4a9',
'trace_dtn_row115.md':'0e5afed52383c7bb131400646c97d3fc6a538cfc',
'clock_review126.md':'f526a89450acc68b9835e4c926135eed6ffd2a45',
'clock_cumulative_review126.md':'da0333109066c57a6cc59b244048b36f0c1c8354',
}
for n,h in PINS.items():
    opts=[HERE/n]+[HERE.parent/f'r{k}_research'/n for k in (129,128,127,126,117,115,114,113)]
    p=next(p for p in opts if p.is_file()); b=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n
Z=(0,0,0)
def va(a,b):return tuple(x+y for x,y in zip(a,b))
def vm(a,b):return tuple(x-y for x,y in zip(a,b))
def vs(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def qmul(a,b):
    s,v=a[0],a[1:]; t,w=b[0],b[1:]
    return (s*t-dot(v,w),)+va(va(vs(s,w),vs(t,v)),cross(v,w))
def qi(a):return (a[0],)+vs(-1,a[1:])
def uq(v):
    r=dot(v,v);return (Q(1-r,1+r),)+tuple(Q(2*x,1+r) for x in v)
def rot(q,v):return qmul(qmul(q,(0,)+v),qi(q))[1:]
def norm(v):return 4*dot(v,v)
# The author uses a different algebra implementation: independent derivative
# at actual positive nontemporal links by the scalar part of quaternion
# product with T_a (−iσa/2 in the same quaternion convention).
rots=[uq(v) for v in ((0,0,0),(1,0,0),(0,1,1),(1,-2,1),(2,1,-1))]
units=[(Q(0),)+tuple(Q(int(a==b),2) for b in range(3)) for a in range(3)]
nrat=0
for g,h,M in product(rots,repeat=3):
    forward=qmul(h,qi(g))
    incoming=qmul(qi(g),h)
    assert qmul(qmul(qi(g),forward),g)==incoming
    for which,p in enumerate((forward,incoming)):
        # The earlier-link g stays fixed; incoming uses right derivative.
        d=[qmul(T,p)[0] if not which else qmul(p,T)[0] for T in units]
        comp=vs(2,p[1:])
        assert tuple(-4*a for a in d)==comp
        # Second derivative of log k per generator, normalized by beta.
        dd=[qmul(T,qmul(T,p))[0] if not which else qmul(qmul(p,T),T)[0] for T in units]
        assert dd==[-p[0]/4]*3
        for beta in (Q(3),Q(11)):
            second=sum(beta*beta*j*j+beta*k for j,k in zip(d,dd))
            assert beta*norm(p[1:])/4==4*second/beta+3*p[0]
        assert norm(rot(M,p[1:]))==norm(p[1:])
        nrat+=1
# Independently compute complete genuine weak-link plaquette jets. At
# U_e(t)=1+w_e t + O(t²), w_e is imaginary (2v_e); the t² imaginary
# coefficient of a genuine ordered loop is sum_{a<b} w_a cross w_b.
# For adjoint transport the t² correction is 2 w_e cross the translated
# t-linear coefficient. No author fixture, numpy, empirical extrapolation.
def fixture(N,marks):
    cells=list(product(range(N),repeat=4)); axes=range(4); tau=0
    def shift(x,i,s):return tuple((a+s)%N if k==i else a for k,a in enumerate(x))
    W={(x,r):vs(2,v) for x,r,v in marks}
    def edge(x,i,s):
        y=shift(x,i,s)
        return (W.get((x,i),Z) if s==1 else vs(-1,W.get((y,i),Z))),y
    f={}
    for x in cells:
        for i,j in product(axes,repeat=2):
            y=x; w=[]
            for k,s in ((i,1),(j,1),(i,-1),(j,-1)):
                z,y=edge(y,k,s);w.append(z)
            assert y==x
            first=Z;second=Z
            for a in range(4):
                first=va(first,w[a])
                for b in range(a+1,4):second=va(second,cross(w[a],w[b]))
            f[x,i,j]=(first,second)
    def add(a,b):return va(a[0],b[0]),va(a[1],b[1])
    def neg(a):return vs(-1,a[0]),vs(-1,a[1])
    def sub(a,b):return add(a,neg(b))
    def half(a):return vs(Q(1,2),a[0]),vs(Q(1,2),a[1])
    def T(F,i,s,x):
        w,y=edge(x,i,s)
        u,v=F(y);return u,va(v,vs(2,cross(w,u)))
    def D(F,i,x):return sub(T(F,i,1,x),F(x))
    def Cmt(F,i,s,j,t,x):
        return sub(T(lambda y:T(F,j,t,y),i,s,x),T(lambda y:T(F,i,s,y),j,t,x))
    def jetdot(a,b):
        return 4*dot(a[0],b[0]),4*(dot(a[0],b[1])+dot(a[1],b[0]))
    def jetadd(a,b):return a[0]+b[0],a[1]+b[1]
    S=C=(0,0); sites_nonzero=0
    for x in cells:
        s_loc=c_loc=div=(0,0)
        for k,r in product(axes,repeat=2):
            F=lambda z:f[z,k,r];G=lambda z:f[z,tau,r];L=lambda z:f[z,tau,k]
            assert f[x,k,r]==neg(f[x,r,k])
            A=lambda z:half(add(G(z),T(G,tau,-1,z)))
            J=lambda z:add(add(D(G,k,z),D(lambda y:f[y,r,k],tau,z)),D(lambda y:f[y,k,tau],r,z))
            assert J(x)[0]==Z
            cv=add(half(add(J(x),T(J,tau,-1,x))),half(add(Cmt(G,k,1,tau,-1,x),Cmt(L,tau,-1,r,1,x))))
            s_loc=jetadd(s_loc,jetdot(F(x),D(A,k,x)))
            c_loc=jetadd(c_loc,jetdot(F(x),cv))
            g=lambda z:jetdot(F(z),T(F,tau,1,z))
            p,q=g(x),g(shift(x,tau,-1));div=jetadd(div,(p[0]-q[0],p[1]-q[1]))
        assert tuple(4*a for a in s_loc)==tuple(2*a+b for a,b in zip(c_loc,div))
        S=jetadd(S,s_loc);C=jetadd(C,c_loc)
        sites_nonzero+=c_loc[1]!=0
    assert C[0]==0 and C[1]==2*S[1]
    return C[1],sites_nonzero
marks=[((0,1,0,1),3,(0,0,1)),((1,0,0,1),1,(0,1,0)),((0,0,0,1),0,(1,0,0))]
checks=0
for N,axes_bits in [(4,b) for b in product((0,1),repeat=4)]+[(6,(0,0,0,0)),(6,(1,0,0,0))]:
    target=[]
    for x,i,v in marks:
        y=tuple((-a-int(j==i))%N if axes_bits[j] else a for j,a in enumerate(x))
        target.append((y,i,vs(-1,v) if axes_bits[i] else v))
    coeff,support=fixture(N,target)
    assert coeff==(-32 if axes_bits[0] else 32) and support>0,(N,axes_bits,coeff)
    checks+=1
# Noncommuting same-center product comparison on two disjoint raw anchors;
# arbitrary non-product J, and actual independent internal derivatives.
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def adj(A):return [list(r) for r in zip(*A)]
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def mm(*xs):
    out=xs[0]
    for t in xs[1:]:out=mul(out,t)
    return out
def subm(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def ten(A,B):return [[a*b for a in r for b in t] for r in A for t in B]
def inverse(A):
    n=len(A); aug=[list(map(Q,row))+eye(n)[i] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if aug[j][i]);aug[i],aug[j]=aug[j],aug[i]
        p=aug[i][i];aug[i]=[a/p for a in aug[i]]
        for j in range(n):
            if i!=j:
                p=aug[j][i];aug[j]=[a-p*b for a,b in zip(aug[j],aug[i])]
    return [a[n:] for a in aug]
I=eye(2); D=[[Q(0),Q(1)],[Q(-1),Q(0)]]
nonzero=0; collisions=0
for i,j,k in product(range(1,5),repeat=3):
    J=[[Q(1),Q(i),Q(0),Q(j)],[Q(0),Q(2),Q(k),Q(-1)],[Q(0),Q(0),Q(3),Q(2)],[Q(0),Q(0),Q(0),Q(1)]]
    Ji=inverse(J);Jt=adj(J);Jit=adj(Ji);C=mul(J,Jt)
    Mx=ten([[Q(i),Q(0)],[Q(0),Q(-j)]],I)
    My=ten(I,[[Q(k),Q(0)],[Q(0),Q(-i)]])
    Lx,Rx=ten(D,I),ten(D,I); Ly,Ry=ten(I,D),ten(I,D)
    ax,bx=mm(Ji,Lx,Mx,J),mm(Jt,Rx,Jit)
    ay,by=mm(Ji,Ly,My,J),mm(Jt,Ry,Jit)
    hx,hy=mm(Ji,Lx,Mx,C,Rx,Jit),mm(Ji,Ly,My,C,Ry,Jit)
    assert hx==mul(ax,bx) and hy==mul(ay,by)
    assert mul(ax,ay)==mul(ay,ax) and mul(bx,by)==mul(by,bx)
    actual=mm(Ji,Lx,Ly,Mx,My,C,Ry,Rx,Jit)
    err=subm(mul(hx,hy),actual)
    assert err==mm(ax,subm(mul(bx,ay),mul(ay,bx)),by)
    nonzero+=any(any(r) for r in err)
    collisions+=1
assert nonzero>0
# Reflection of an original shifted bond/site even scalar source; with
# r=e^h, R u=r^{-b}u, b=0(site) or 1(positive bond).
weights=0
for i,j,b in product(range(1,9),range(1,9),range(2)):
    r=Q(10+i,10);c=Q(j,11)
    # scalar polynomial with temporal Laplacian and fixed spatial difference
    av=lambda r:(1+r)/2
    lap=lambda r:(r+1/r-2)/4
    ps=[lambda r:lap(r),lambda r:c*av(r)*av(1/r),lambda r:c*av(r)]
    for f in ps:
        direct=((1-1/r)*f(r)-(1-r)*f(1/r)*r**(-b))/2
        factored=(1-1/r)*(f(r)+r**(1-b)*f(1/r))/2
        assert direct==factored
        weights+=1
    # even hard pivot exact lower on s near soft band through bounded h.
    s=(r-1)**2/r
    nodes=[Q(2),Q(5,2),Q(3),Q(7,2)]
    pivot=Q(1);x=Q(j,100)
    def Phi(z):
        out=1/(s+z)
        for Z in nodes:out*= (Z-z)/(Z+s)
        return out
    bound=pivot*Phi(pivot)
    for Z in nodes:bound*=Z/(Z-pivot)
    assert x*Phi(x)<=bound
    sigma=(r-1/r)/2
    assert sigma*sigma==s*(1+s/4)
    K=x*(1-x/4)*Phi(x)/(1+s/4)
    assert 0<K<=x/(x+s)
    weights+=1
print('PASS independent',len(PINS),'pinned bytes;',nrat,'actual later endpoint and repeated-trace checks;',
      checks,'actual weak-link cube/periodic parity jets; ',collisions,'relative collision tests (',nonzero,'nonzero);',
      weights,'centered temporal reflection and hard-pivot identities.')
