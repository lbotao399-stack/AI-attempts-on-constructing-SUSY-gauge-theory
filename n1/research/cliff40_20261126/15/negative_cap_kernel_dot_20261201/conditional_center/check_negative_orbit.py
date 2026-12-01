"""Actual N=36 rational SU(2) fields; symmetry orbits, not full Haar values."""
from fractions import Fraction as Q
import sympy as S

N=36
t=N//3
mass=Q(-1,2592)
b=1+mass
eye=S.eye(4)
sigma1=S.Matrix([[0,1],[1,0]])
sigma2=S.Matrix([[0,-S.I],[S.I,0]])
sigma3=S.diag(1,-1)
gg=[S.kronecker_product(sigma3,S.eye(2))]+[S.kronecker_product(sigma1,M) for M in [sigma1,sigma2,sigma3]]
C=gg[2]
assert C.T==-C and C**2==eye
for i in range(4):
    assert gg[i].T*C==-C*gg[i]
    for j in range(4):
        assert gg[i]*gg[j]+gg[j]*gg[i]==(2*eye if i==j else S.zeros(4))
blade=[gg[0]*gg[j] for j in (1,2,3)]

def mul(x,y):
    return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def inv(z):
    assert z[0]**2+z[1]**2==1
    return (z[0],-z[1])
def phases(period,z=(Q(3,5),Q(4,5))):
    return [z if j%period<period//2 else inv(z) for j in range(N)]
def links(increments):
    z=[(Q(1),Q(0))]
    for inc in increments:
        z.append(mul(z[-1],inc))
    assert z[-1]==z[0]
    z.pop()
    plaquettes=[mul(z[(j+1)%N],inv(z[j])) for j in range(N)]
    assert plaquettes==increments
    return z,plaquettes

def rat(x):
    return S.Rational(x.numerator,x.denominator)

def K(l):
    assert 0<l<N
    f=(eye+gg[0])*(rat(b**(N-l-1))/2)
    h=(eye-gg[0])*(rat(b**(l-1))/2)
    return (f-h)/rat(1+b**N)

def direct(incs):
    # All three spatial links are independent of space and commute. Spatial
    # plaquettes are identity; temporal links are identity. Each electric
    # clover has two plaquettes from t and two from t−1, all in color 3.
    F=[]
    for d in incs:
        _,p=links(d)
        F.append([(p[j][1]+p[j-1][1])/2 for j in range(N)])
    def aij(i,j,l):
        return sum(F[i][(h+l)%N]*F[j][h] for h in range(N))/N
    # Independently contract four-component matrices with both physical readouts.
    def rows(A):
        return (S.trace(C*A),S.trace(C*gg[0]*A))
    def G(l):
        out=S.zeros(4)
        for i in range(3):
            for j in range(3):
                out+=rat(aij(i,j,l))*blade[i]*K(l)*C.inv()*blade[j].T
        return rows(out)
    def Phi(l):
        out=S.zeros(4)
        for i in range(3):
            for j in range(3):
                for a in (1,-1):
                    coeff=rat((aij(i,j,l+a)-aij(i,j,l))/2)
                    out+=coeff*blade[i]*(eye-a*gg[0])*K(l+a)*C.inv()*blade[j].T
        return rows(out)
    c=G(t); prev=G(t-1); nxt=G(t+1)
    D=(nxt[0]-prev[0])/2
    g=(prev[1]-nxt[1])/2
    W=c[1]*g+c[0]*D
    I=D*Phi(t)[0]+g*Phi(t)[1]
    assert W>0
    # A full independent check of the EOM cancellation with the neutral
    # Wilson kernel: the coincident antiperiodic contact is the unit matrix
    # and the three disjoint shifts appearing here have identically zero EOM.
    def raw_kernel(l):
        if l==0:
            return eye*rat(b**(N-1)/(1+b**N))
        return K(l)
    for l in (0,t-1,t,t+1):
        kp=raw_kernel(l+1)
        km=raw_kernel(l-1) if l>0 else -raw_kernel(N-1)
        eom=rat(b)*raw_kernel(l)-(eye-gg[0])*kp/2-(eye+gg[0])*km/2
        assert eom==(eye if l==0 else S.zeros(4))
    # Tau1 = derivative of c2, Tau2 = derivative of c1 for this pure E field.
    assert 2*(-g) == rat(b)*c[0] -(prev[0]+nxt[0])/2-g+Phi(t)[0]
    assert 2*D == rat(b)*c[1] -(prev[1]+nxt[1])/2+D+Phi(t)[1]
    p=g*D+D*(-g)
    assert p==0
    A=[sum(aij(i,i,l) for i in range(3)) for l in (t-1,t,t+1)]
    prediction=rat((A[0]+A[2])/(2*A[1])*2*b/(1+b*b)-b)
    assert I/W==prediction
    return A,I/W,(c[1]>0,g>0)

if __name__=="__main__":
    full=[[(Q(0),Q(1))]*N,phases(N),[(Q(1),Q(0))]*N]
    A0,R0,S0=direct(full)
    assert A0==[Q(193,225),Q(59,75),Q(161,225)]
    assert R0==rat(2*b/(1+b*b)-b)
    assert R0>S.Rational(1,32000)
    full[-1]=phases(t)
    A1,R1,S1=direct(full)
    assert R1<0
    id=[(Q(1),Q(0))]*N
    A2,R2,S2=direct([id,phases(N//2),id])
    assert A2==[Q(-16,45),Q(-16,75),Q(-16,225)]
    assert R2==R0 and S2==(True,True)
    K0=10**6
    z=(Q(K0*K0-1,K0*K0+1),Q(2*K0,K0*K0+1))
    assert (z[0]-1)**2+z[1]**2 < Q(4,K0*K0)
    # Conservative full all-color operator bound: two spatial
    # projected shifts, adjoint factor two, max power nine.
    assert Q(72,K0) < Q(2,N)
    A3,R3,S3=direct([id,phases(N//2,z),id])
    assert R3==R0 and S3==(True,True)
    print("A−,A0,A+, I/W, (c2>0,G+>0)")
    for A,R,pos in ((A0,R0,S0),(A1,R1,S1),(A2,R2,S2),(A3,R3,S3)):
        print(A,R,pos)
