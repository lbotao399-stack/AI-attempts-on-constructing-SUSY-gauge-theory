# own exact checks, pure python Fractions; no code shared with the packet
from fractions import Fraction as F
import random, itertools, math
random.seed(20261230)
class Q:  # Gaussian rational
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): o=q(o); return Q(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return Q(-s.a,-s.b)
    def __sub__(s,o): return s+(-q(o))
    def __rsub__(s,o): return q(o)-s
    def __mul__(s,o): o=q(o); return Q(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def inv(s): n=s.a**2+s.b**2; return Q(s.a/n,-s.b/n)
    def __eq__(s,o): o=q(o); return s.a==o.a and s.b==o.b
    def __repr__(s): return f"({s.a}+{s.b}i)"
def q(x): return x if isinstance(x,Q) else Q(x)
I=Q(0,1)
def mm(A,B): return [[sum((A[i][k]*B[k][j] for k in range(len(B))),Q(0)) for j in range(len(B[0]))] for i in range(len(A))]
def ad(A,B): return [[x+y for x,y in zip(r,s)] for r,s in zip(A,B)]
def sc(c,A): return [[c*x for x in r] for r in A]
def eye(n): return [[Q(int(i==j)) for j in range(n)] for i in range(n)]
def tr(A): return sum((A[i][i] for i in range(len(A))),Q(0))
def T(A): return [list(r) for r in zip(*A)]
def eq(A,B): return all(x==y for r,s in zip(A,B) for x,y in zip(r,s))
def kron(A,B): return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def det(A):
    A=[r[:] for r in A]; n=len(A); d=Q(1)
    for i in range(n):
        p=next((k for k in range(i,n) if not A[k][i]==0),None)
        if p is None: return Q(0)
        if p!=i: A[i],A[p]=A[p],A[i]; d=-d
        d=d*A[i][i]; iv=A[i][i].inv()
        for k in range(i+1,n):
            f=A[k][i]*iv
            if not f==0: A[k]=[x-f*y for x,y in zip(A[k],A[i])]
    return d
def inv(A):
    n=len(A); M=[r[:]+e for r,e in zip(A,eye(n))]
    for i in range(n):
        p=next(k for k in range(i,n) if not M[k][i]==0); M[i],M[p]=M[p],M[i]
        iv=M[i][i].inv(); M[i]=[x*iv for x in M[i]]
        for k in range(n):
            if k!=i:
                f=M[k][i]; M[k]=[x-f*y for x,y in zip(M[k],M[i])]
    return [r[n:] for r in M]
def rnd(n,m,cx=False): return [[Q(random.randint(-4,4),random.randint(-4,4) if cx else 0) for _ in range(m)] for _ in range(n)]
# Clifford in Dirac-type basis (theirs is chiral)
s0=eye(2); s1=[[Q(0),Q(1)],[Q(1),Q(0)]]; s2=[[Q(0),-I],[I,Q(0)]]; s3=[[Q(1),Q(0)],[Q(0),Q(-1)]]
g=[kron(s3,s0),kron(s2,s1),kron(s2,s2),kron(s2,s3)]
for a in range(4):
    for b in range(4): assert eq(ad(mm(g[a],g[b]),mm(g[b],g[a])),sc(Q(2*int(a==b)),eye(4)))
g5=mm(mm(g[0],g[1]),mm(g[2],g[3])); assert eq(mm(g5,g5),eye(4))
print('Clifford basis ok')
# matter trace with chiral projector
def slash(p): return [[sum((Q(p[k])*g[k][i][j] for k in range(4)),Q(0)) for j in range(4)] for i in range(4)]
P=sc(Q(F(1,2)),ad(eye(4),g5))
ok=0
for _ in range(50):
    m=[F(random.randint(-9,9)*2+1,2) for _ in range(4)]
    for a in range(4):
        e=[F(int(k==a)) for k in range(4)]; mp=[x+y for x,y in zip(m,e)]
        t=tr(mm(mm(P,mm(g[1],slash(m))),mm(g[1],slash(mp))))
        d=sum(x*y for x,y in zip(m,mp)); assert t==2*(2*m[1]*mp[1]-d)
        rr=sum(x*x for x in m); r2=sum(x*x for x in mp)
        # removes tadpoles: 2*num + r^2 + r'^2 = 4m1^2+1+4 delta m1
        assert 2*(2*m[1]*mp[1]-d)+rr+r2==4*m[1]**2+1+4*int(a==1)*m[1]; ok+=1
print('Weyl loop trace -> (4p1^2+q^2+4 delta p1 q)/2 minus tadpoles:',ok,'exact cases')
# S^3 moments exact via Gamma ratios
def mom(*k):
    n=sum(k); num=F(1)
    for x in k:
        for j in range(1,2*x,2): num*=j
    den=F(1)
    for j in range(n): den*=4+2*j
    return num/den
m2,m22,m4=mom(1),mom(1,1),mom(2); print('S3 moments',m2,m22,m4,'matter mean',16*m22-16*m4+8*m2,'gauge',m2-4*m22-1,'mass',4-2+4*m2)
# gauge eliminations
c=0
while c<20:
    n,r=5,2
    R=rnd(n,r);
    # H symmetric with HR=0: H=N^T N, N R=0
    A=rnd(r,n)
    if det(mm(A,R))==0: continue
    Pj=ad(eye(n),sc(Q(-1),mm(mm(R,inv(mm(A,R))),A)))
    N=mm(rnd(4,n),Pj); H=mm(T(N),N); assert eq(mm(H,R),[[Q(0)]*r for _ in range(n)])
    L=rnd(r,n); D=rnd(r,n)
    if det(mm(L,R))==0 or det(mm(D,R))==0: continue
    S=ad(eye(n),mm(mm(R,inv(mm(L,R))),ad(D,sc(Q(-1),L))))
    assert eq(mm(L,S),D) and eq(mm(mm(T(S),H),S),H)
    ds=det(S); assert ds*det(mm(L,R))==det(mm(D,R))
    assert det(ad(H,mm(T(D),D)))==ds*ds*det(ad(H,mm(T(L),L))); c+=1
print('first gauge elimination: exact cases',c)
c=0
while c<20:
    nu,nf,nw=3,2,4
    K0=rnd(nu,nu); K=ad(mm(T(K0),K0),eye(nu)); D=rnd(nw,nu); M=rnd(nw,nf); kap=Q(F(random.randint(1,9),7))
    G=mm(T(M),M)
    if det(G)==0: continue
    Z=lambda a,b:[[Q(0)]*b for _ in range(a)]
    row=[x+y+z for x,y,z in zip(sc(Q(-1),D),sc(Q(-1),M),eye(nw))]
    gr=[x+y+z for x,y,z in zip(Z(nf,nu),Z(nf,nf),T(M))]
    KK=[x+[Q(0)]*(nf+nw) for x in K]+Z(nf+nw,nu+nf+nw)
    J=ad(ad(KK,sc(kap,mm(T(row),row))),mm(T(gr),gr))
    k=Q(1)
    for _ in range(nw): k=k*kap
    assert det(J)==det(K)*k*det(G)*det(G); c+=1
print('second gauge elimination det=detK kappa^nw det(M*M)^2: exact cases',c)
# color
Tj=[]
eps=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
for j in range(3): Tj.append([[Q(0,-2*eps(j,k,l)) for k in range(3)] for l in range(3)])
S=[[Q(0)]*3 for _ in range(3)]
for t in Tj: S=ad(S,mm(t,t))
assert eq(S,sc(Q(8),eye(3))); print('sum_j T_j^2 = 8 I')
# tangent one pole and integrand
for _ in range(50):
    U,V,B=rnd(4,4,1),rnd(4,4,1),rnd(4,4,1)
    g_ax=sc(I*Q(F(1,2)),mm(g[0],g5)); gi=inv(g_ax)
    dD=sc(I*Q(F(1,2)),g[0])
    def dR(X): return sc(Q(-1),ad(mm(X,U),mm(V,X)))
    assert tr(ad(dR(eye(4)),sc(Q(2)*I,mm(g[0],dR(dD)))))==0
    assert tr(ad(mm(gi,dR(g_ax)),sc(Q(2)*I,mm(g[0],dR(dD)))))==0
print('one-pole test annihilates U K+K V+B for mass and axial: 50 random')
for _ in range(50):
    k=[F(random.randint(1,9),random.randint(1,5)) for _ in range(4)]; r2=sum(x*x for x in k)
    ks=slash(k)
    dm=sc(Q(4/r2),eye(4))                       # d_mu (i kslash/2+mu)^-1
    Dk=sc(I*Q(F(1,2)),ks); Di=inv(Dk)
    assert eq(dm,sc(Q(-1),mm(Di,Di)))            # exact inverse derivative
    dp=sc(Q(-1),mm(mm(Di,sc(I*Q(F(1,2)),g[0])),Di))
    dax=sc(Q(-1),mm(mm(Di,g_ax),Di))
    def sand(X):
        s=[[Q(0)]*4 for _ in range(4)]
        for v in range(4): s=ad(s,mm(mm(g[v],X),g[v]))
        return sc(Q(F(8,4)),s)                   # C_A/4 times gamma X gamma, times 1/r^2 below
    mass=tr(ad(sand(dm),sc(Q(2)*I,mm(g[0],sand(dp)))))*Q(F(1,4)/r2)
    assert mass==8*(2+4*k[0]**2/r2)/r2**2
    # sign: their R=+1/4 with covariance r^-2; axial must vanish pointwise
    ax=tr(ad(mm(gi,sand(dax)),sc(Q(2)*I,mm(g[0],sand(dp)))))
    assert ax==0
print('mass integrand = 8(2+4w0^2)/r^4 and axial = 0 pointwise: 50 random momenta')
# Wick traces
cand=[]
mon=[eye(4)]
for n in range(1,5):
    for c_ in itertools.combinations(range(4),n):
        X=eye(4)
        for a in c_: X=mm(X,g[a])
        mon.append(X)
C=[X for X in mon if eq(T(X),sc(Q(-1),X)) and all(eq(T(mm(X,h)),mm(X,h)) for h in g)]
print('charge matrices found',len(C)); C=C[0]; Ci=inv(C); Qm=sc(Q(F(1,2)),ad(eye(4),sc(Q(-1),g5)))
def wick(A,B,K):
    s=Q(0)
    for a,b,c_,d in itertools.product(range(4),repeat=4):
        if A[a][b]==0 or B[c_][d]==0: continue
        s=s+A[a][b]*B[c_][d]*(K[a][d]*K[b][c_]-K[a][c_]*K[b][d])
    return s*Q(F(3,4))
for _ in range(5):
    u=[F(random.randint(1,7),random.randint(1,4)) for _ in range(4)]; u2=sum(x*x for x in u)
    K=mm(slash(u),Ci)
    pm=wick(mm(C,P),mm(C,Qm),K); pp=wick(mm(C,P),mm(C,P),K)
    ax=sum((wick(mm(C,mm(h,g5)),mm(C,mm(h,g5)),K) for h in g),Q(0))
    print('pair/u2',(pm*Q(1/u2)).a,'same chirality',pp.a,'axial/u2',(ax*Q(1/u2)).a,'ratio -4 pair/axial',(Q(-4)*pm*ax.inv()).a)
