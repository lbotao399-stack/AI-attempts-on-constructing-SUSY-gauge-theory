"""Independent finite checks for the modified November integration step.
Shares no code with the packet. Finite algebra and exponent bookkeeping only."""
import cmath, itertools, math, random
from fractions import Fraction as Q
import numpy as np
rng=np.random.default_rng(20261229); n_checks=0
def ok(c,msg):
    global n_checks; n_checks+=1
    if not c: raise SystemExit('FAIL '+msg)
# 1. the complex density identity (2): active, frozen and no-hole normalizations
def clog(z): return cmath.log(z)
for trial in range(60):
    dimG=3; Nnt=int(rng.integers(3,6)); F=int(rng.integers(1,Nnt)); act=Nnt-F
    n=dimG*Nnt; na=dimG*act; rows=n+4
    R=rng.normal(size=(rows,n)); f=rng.normal(size=rows)
    P=np.zeros((n,n)); P[:na,:na]=np.eye(na); LP=R@P
    A=LP.T@LP+np.eye(n)-P; j=LP.T@f
    Af=R.T@R                                    # no-hole precision
    N=rng.normal(size=(n,n)); N=N+N.T; N[na:,:]=0; N[:,na:]=0
    C=np.linalg.inv(A)+1e-3*N/np.linalg.norm(N,2)*np.linalg.eigvalsh(np.linalg.inv(A))[0]*300
    abar=np.zeros(n); abar[:na]=-np.linalg.solve(A,j)[:na]+0.05*rng.normal(size=na)
    y=float(rng.uniform(5,40)); g=y**-.5
    beta=complex(rng.uniform(.5,2)*y,rng.uniform(-1,1)*y); jH=0.37
    Z=np.zeros(n); Z[:na]=rng.normal(size=na); a=abar+g*Z
    lhs=-beta/2*np.sum((LP@a+f)**2)
    E=A@C-np.eye(n); Ci=np.linalg.inv(C)
    # Lebesgue da on the active coordinates, Haar density j(0) per active link,
    # against the normalized complex Gaussian of covariance yC/beta in Z
    ld=lambda M: np.linalg.slogdet(M)[1]
    lsb=dimG/2*clog(2*math.pi/beta)+math.log(jH)
    logref=(-beta/(2*y)*(Z@Ci@Z)-.5*(na*clog(2*math.pi*y/beta)+ld(C)))
    exact=lhs+act*math.log(jH)+na*math.log(g)-logref
    r=LP@abar+f
    paper=(Nnt*lsb-.5*ld(Af)) + (-beta/2*(r@r)-beta*g*((A@abar+j)@Z)
          +beta/(2*y)*(Z@(Ci-A)@Z)-F*lsb-.5*(ld(A)-ld(Af))+.5*ld(np.eye(n)+E))
    ok(abs(exact-paper)<1e-7*(1+abs(exact)),'density identity')
    # ordered inverse series
    S=sum(np.linalg.matrix_power(-E,k) for k in range(1,60))@A
    if np.linalg.norm(E,2)<.7: ok(np.linalg.norm(S-(Ci-A))<1e-6*np.linalg.norm(A),'inverse series')
    # complex marginal: modulus is a constant times the real comparison density
    I=sorted(rng.choice(na,size=int(rng.integers(1,na+1)),replace=False)); CI=C[np.ix_(I,I)]; d=len(I); a0=beta.real
    z=rng.normal(size=d); q=z@np.linalg.solve(CI,z)
    m=abs(cmath.exp(d/2*clog(beta/(2*math.pi*y))-beta*q/(2*y)))
    r0=math.exp(d/2*math.log(a0/(2*math.pi*y))-a0*q/(2*y))
    ok(abs(m/r0-(abs(beta)/a0)**(d/2))<1e-8*m/r0,'marginal modulus')
# 2. the sector: |Im|<=3y/(1+log y)^30, Re>=y/2 gives (3); then the width needed
for ly in (3.,10.,50.,1e3):
    rat=6/(1+ly)**30
    ok(.25*math.log1p(rat**2)<=9/(1+ly)**60*(1+1e-9),'constant nine')
# (1+b)^4 with b~(log)^2 costs (log)^8; the loss is (log)^(-2w): any w>4 is enough
ok(8-2*30<0,'sector width'); ok(all((8-2*w<0)==(w>4) for w in range(1,31)),'threshold width')
# 3. small-support power count. Response types: constant 1, linear 2, remainder 3
cost={'c':1,'l':2,'r':3}
def killed(w):
    w=''.join(sorted(w)); k=len(w)
    if k==1: return True                                  # colour invariance
    if k==2: return 'c' in w or w=='ll'                   # gradients, affine pairs
    if k==3: return w in('ccc','ccl')                     # (13.12)
    if k==4: return w=='cccc'
    return False
for k in range(1,7):
    left=[sum(cost[x] for x in w) for w in itertools.product('clr',repeat=k) if not killed(w)]
    if left: ok(min(left)==5 if 2<=k<=5 else min(left)>=5,'scalar jets degree %d'%k)
# scalar per parent
ok(4-5==-1,'scalar')
# open slots cost 3/2 each, contracted pair 5 after h; two open slots gain 2 from their jets
H=Q(3,2)
for d in range(2,41,2):
    for q in range(0,d//2+1):
        opn=d-2*q; e=4-H*opn-5*q
        if d==2 and q==0: e-=2                            # zero value and first derivative
        ok(e<=-1,'regular word d=%d q=%d: %s'%(d,q,e))
# odd marked words, no anchor sum, contracted pair 8 : (10)
for d in range(3,41,2):
    for q in range(0,(d-1)//2+1): ok(-H*(d-2*q)-8*q<=-Q(9,2),'odd word')
ok(-H-2==-Q(7,2) and -H-3==-Q(9,2) and -Q(5,2)-2==-Q(9,2),'one slot')
# 4. encoding cost: min over u of s+b/(u h^2)+u is s+2 sqrt(b)/h
for _ in range(200):
    b,h,s=(float(x) for x in rng.uniform([1,5,0],[50,500,.1])); u=math.sqrt(b)/h
    v=s+b/(u*h*h)+u; ok(abs(v-(s+2*math.sqrt(b)/h))<1e-12 and all(s+b/(w*h*h)+w>=v-1e-12 for w in (u/3,u/1.1,u*1.1,u*3)),'encoding')
# 5. two-term logarithm: sign and factor of the covariance in (7) by exact expansion
for _ in range(200):
    p=[Q(random.randint(1,9)) for _ in range(4)]; t=sum(p); p=[x/t for x in p]
    T1=[[Q(random.randint(-5,5),7) for _ in range(4)] for _ in range(3)]; T2=[[Q(random.randint(-5,5),7) for _ in range(4)] for _ in range(3)]
    Ex=lambda v: sum(a*b for a,b in zip(p,v))
    s1=[sum(T1[i][w] for i in range(3)) for w in range(4)]; s2=[sum(T2[i][w] for i in range(3)) for w in range(4)]
    m1=Ex(s1); m2=Ex([s2[w]+s1[w]**2/2 for w in range(4)])        # moments of exp(z s1+z^2 s2)
    lhs=m2-m1**2/2
    rhs=Ex(s2)+Q(1,2)*sum(Ex([T1[i][w]*T1[k][w] for w in range(4)])-Ex(T1[i])*Ex(T1[k]) for i in range(3) for k in range(3))
    ok(lhs==rhs,'cumulant')
# 6. startup: price left at a failed plaquette, and the energy per flagged site
for k in range(1,200):
    r=1+Q(k,100); ok(r*r/2-Q(1,8)*r>=Q(3,8)*r*r,'failed plaquette')
ok(Q(1,2)*Q(3,8)*Q(1,4)==Q(3,64),'flag energy')
# 7. SU(2) one-loop increment with price 1-Tr/2: adjoint Casimir 8 in this metric
s=[np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]; T=[1j*m for m in s]
ip=lambda X,Y:(np.trace(X.conj().T@Y).real)/2
ad=[[[ip(T[c],T[a]@T[b]-T[b]@T[a]) for b in range(3)] for c in range(3)] for a in range(3)]
K=np.array([[np.trace(np.array(ad[a])@np.array(ad[b])) for b in range(3)] for a in range(3)])
ok(np.allclose(K,-8*np.eye(3)) and np.allclose([[ip(x,y) for y in T] for x in T],np.eye(3)),'Casimir'); ok(Q(11*8,24)==Q(11,3),'increment')
print('PASS',n_checks,'checks')
