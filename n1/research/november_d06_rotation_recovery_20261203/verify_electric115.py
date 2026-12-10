"""Finite exact checks for R115 temporal trace. No continuum assertion."""
from fractions import Fraction as F
from math import factorial, comb
import sympy as s

def haar(k):
    if k % 2: return F(0)
    m=k//2
    return F(comb(2*m,m), (m+1)*4**m)

def add(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,v in enumerate(a): c[i]+=v
    for i,v in enumerate(b): c[i]+=v
    return c

def char(m):
    a,b=[F(1)],[F(0),F(2)]
    if m==0: return a
    for _ in range(1,m):
        a,b=b,add([F(0)]+[2*x for x in b],[-x for x in a])
    return b

def c(n,k):
    return F(1,2**(n+2*k)*factorial(k)*factorial(n+k))

def coeff(n,l):
    q=l-(n-1)
    return 2*c(n,q//2) if q>=0 and q%2==0 else F(0)

haar_checks=ode_checks=marked_checks=0
for n in range(1,11):
    C=char(n-1)
    for l in range(28):
        v=sum(a*haar(l+m) for m,a in enumerate(C))/n/factorial(l)
        assert v==coeff(n,l)
        haar_checks+=1
        for d in (1,2):
            v=sum(a*haar(l+m+d) for m,a in enumerate(C))/n/factorial(l)
            assert v==coeff(n,l+d)*F(factorial(l+d),factorial(l))
            marked_checks+=1
    for k in range(1,15):
        nu=n+2*k-1
        assert (nu*(nu-1)+3*nu-(n*n-1))*c(n,k)==c(n,k-1)
        ode_checks+=1

# Exact quotient-contact at arbitrary finite rational beta for formal series polynomials.
contact_checks=0
for n in range(1,9):
    for beta in (F(1,3),F(2,3),F(7,4)):
        terms=[(2*c(n,k),n+2*k-1) for k in range(7)]
        l=sum(c0*beta**nu for c0,nu in terms)
        l1=sum(c0*nu*beta**(nu-1) for c0,nu in terms if nu>0)
        l2=sum(c0*nu*(nu-1)*beta**(nu-2) for c0,nu in terms if nu>1)
        b=l1/l
        bp=l2/l-b*b
        assert l*(b*b+bp)==l2
        # Only the largest omitted-order right-hand coefficient contributes to truncated ODE.
        assert beta**2*l2+3*beta*l1-(beta**2+n*n-1)*l==-terms[-1][0]*beta**(terms[-1][1]+2)
        contact_checks+=1

# Gaussian saddle first coefficient. At rational hyperbolic points a^2-u^2=1.
saddle_checks=0
for q in (F(0),F(1,10),F(1,5),F(1,3),F(2,5)):
    a=(1+q*q)/(1-q*q)
    u=2*q/(1-q*q)
    def moment(k):
        return F(factorial(2*k),2**k*factorial(k))/a**k
    D2=a*moment(2)/24-u*u*moment(3)/72
    N2=a*D2-a*moment(1)/2+u*u*moment(2)/6
    assert N2-a*D2-1==-1-F(1,2)/(a*a)
    saddle_checks+=1
# At u=0, coefficient of beta^-2 in ratio cos numerator is -1/8.
# D2 = E[x^4]/24, D4 = -E[x^6]/720 + E[x^8]/1152.
a=F(1)
D2=F(3,24); D4=-F(15,720)+F(105,1152)
N2=D2-F(1,2)
N4=D4+F(3,24)-F(15,48)
assert N4-D4-D2*(N2-D2)==-F(1,8)
saddle_checks+=1

# Actual finite-pair algebra, with positive noncommuting X and diagonal local commuting marks.
Q=s.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
L=s.diag(5,3,2,1)
X=Q*L*Q.T
assert X.is_symmetric() and Q.T*Q==s.eye(4)
bs=[s.diag(*arr) for arr in ((2,1,3,2),(0,2,1,3),(-1,1,4,0),(2,0,3,-1))]
ps=[s.diag(*arr)/3 for arr in ((3,1,2,3),(2,2,1,3),(1,3,4,0),(4,1,3,1))]
rs=[b-p for b,p in zip(bs,ps)]
cs=((1,1,1,1),(1,0,-1,0),(1,-1,1,-1),(1,0,-1,0))
ss=((0,0,0,0),(0,1,0,-1),(0,0,0,0),(0,-1,0,1))
cov_checks=parseval_checks=0
for N in (4,6,8):
    Z=s.trace(X**N)
    def nu(f):return s.trace(X**N*f)/Z
    def center(f):return f-nu(f)*s.eye(4)
    def cov(f,t):return s.trace(X**(N-t)*f*X**t*f)/Z
    def hard(f):return sum((-1)**t*cov(f,t) for t in range(N))
    diag=0
    for r in rs: diag+=nu(center(r)**2)
    sm=0
    for v in (*cs,*ss):
        b=center(sum((s.Rational(a,2)*f for a,f in zip(v,bs)),s.zeros(4)))
        p=center(sum((s.Rational(a,2)*f for a,f in zip(v,ps)),s.zeros(4)))
        r=center(sum((s.Rational(a,2)*f for a,f in zip(v,rs)),s.zeros(4)))
        assert b==p+r
        assert 0<=hard(b)<=2*hard(p)+2*hard(r)
        assert 0<=hard(r)<=2*(cov(r,0)-cov(r,1))<=2*cov(r,0)
        sm+=cov(r,0)
        cov_checks+=1
    assert sm==diag
    parseval_checks+=1

print(f"PASS Haar character {haar_checks}, actual marked coefficient {marked_checks}, radial ODE {ode_checks}, truncated-series contact {contact_checks}, Gaussian saddle {saddle_checks}, noncommuting finite hard {cov_checks}, Parseval {parseval_checks}")
