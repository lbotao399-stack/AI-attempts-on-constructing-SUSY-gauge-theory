"""Exact complementary finite checks for imaginary link shifts (R118).
Quadratic Wilson modulus and finite Gaussian exterior algebra only."""
import itertools
import sympy as s
I=s.I
Id=s.eye(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[-I*m for m in sig]
def ex(q,axis):
    return (q+1/q)/2*Id+I*(q-1/q)/2*G[axis]
def su2(a,v):return a*Id+sum((v[j]*G[j] for j in range(3)),s.zeros(2))
base=[su2(s.Rational(3,5),[s.Rational(4,5) if j==i else 0 for j in range(3)]) for i in range(3)]
base+=[su2(s.Rational(12,13),[s.Rational(5,13),0,0])]
qset=[s.Rational(101,100),s.Rational(99,100),s.Rational(1)]
pl=0
for qs in itertools.product(qset,repeat=4):
    for seed in range(6):
        axes=[(seed+j)%3 for j in range(4)]
        U=[base[(seed+j)%4] for j in range(4)]
        V=[ex(q,a)*u for q,a,u in zip(qs,axes,U)]
        for x in V:
            assert s.expand(x.det())==1
        prod=lambda seq:s.prod(seq,s.eye(2))
        # s.prod(Matrix) needs noncommuting multiplication; use explicit order.
        x0=U[0]*U[1]*U[2].inv()*U[3].inv()
        x1=V[0]*V[1]*V[2].inv()*V[3].inv()
        ref=s.expand(s.trace(x0)/2)
        got=s.re(s.expand(s.trace(x1)/2))
        assert s.im(ref)==0
        b2=sum(((q-1/q)/2)**2 for q in qs)
        assert abs(got-ref)<=6*b2 # exact conservative bound for |sinh t/2|<.011
        # Conjugate imaginary shifts establish even real modulus.
        W=[ex(1/q,a)*u for q,a,u in zip(qs,axes,U)]
        got2=s.expand(s.trace(W[0]*W[1]*W[2].inv()*W[3].inv())/2)
        assert got2==s.conjugate(s.expand(s.trace(x1)/2))
        pl+=2

def car(n):
    out=[]
    for i in range(n):
        C=s.zeros(1<<n)
        for k in range(1<<n):
            if (k>>i)&1:C[k^(1<<i),k]=(-1)**((k&((1<<i)-1)).bit_count())
        out.append(C)
    return out
def ext(M):
    n=M.rows; R=s.zeros(1<<n)
    for i in range(1<<n):
        A=[x for x in range(n) if (i>>x)&1]
        for j in range(1<<n):
            B=[x for x in range(n) if (j>>x)&1]
            if len(A)==len(B):R[i,j]=M.extract(A,B).det() if A else 1
    return R
def equal(X,Y):return all(s.expand(x)==0 for x in X-Y)
def L(A,c):
    n=len(c)
    z=-sum((A[i,j]*c[i]*c[j] for i in range(n) for j in range(n)),s.zeros(1<<n))/2
    return s.eye(1<<n)+z+z*z/2 # n<=4
def coeff(M,c,i):return sum((M[i,j]*c[j] for j in range(len(c))),s.zeros(c[0].rows))
ca=0
n=3;c=car(n)
for i in range(1,7):
    Q0=s.eye(n)+s.Matrix(n,n,lambda a,b:s.Rational((i+3*a+2*b)%5-2,51))
    Qz=Q0+s.Matrix(n,n,lambda a,b:I*s.Rational((i+2*a+3*b)%7-3,97))
    A=s.Matrix(n,n,lambda a,b:s.Rational((i+2*a+b)%5-2,13));A=A-A.T
    Az=s.Matrix(n,n,lambda a,b:I*s.Rational((i+a+2*b)%5-2,19));Az=A+(Az-Az.T)
    for M in (Q0,Qz,Qz*Q0.inv(),Q0.inv()*Qz):
        gm=ext(M)
        for k in range(n):
            assert equal(gm*c[k]*gm.inv(),coeff(M.inv(),c,k))
            ca+=1
        assert equal(gm*L(A,c)*gm.inv(),L(M.inv().T*A*M.inv(),c))
        ca+=1
    j0=L(A,c)*ext(Q0);jz=L(Az,c)*ext(Qz)
    M=Qz*Q0.inv()
    # right relative formula, no commutation of Q0 and Qz
    assert equal(jz*j0.inv(),L(Az-M.inv().T*A*M.inv(),c)*ext(M))
    assert equal(j0.inv()*jz,L(Q0.T*(Az-A)*Q0,c)*ext(Q0.inv()*Qz))
    assert equal(j0*jz.inv(),(jz*j0.inv()).inv())
    assert equal(jz.inv()*j0,(j0.inv()*jz).inv())
    ca+=4
    assert not equal(Q0*Qz,Qz*Q0) # genuinely noncommuting fixtures
print(f"exact {pl} SU(2)-continued plaquette modulus/imaginary-sign checks; {ca} noncommuting full Fock exterior/relative factor checks")

