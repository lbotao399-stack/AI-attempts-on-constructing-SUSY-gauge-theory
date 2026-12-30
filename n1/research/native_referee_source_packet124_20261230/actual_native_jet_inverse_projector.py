import sympy as s
t=s.Symbol('t')
A=[s.Matrix([[2,1],[1,3]]),s.Matrix([[0,2],[-1,1]]),s.Matrix([[1,0],[2,-1]])]
I=s.eye(2);Z=s.zeros(2)
def mul(A,B):
    return [sum((A[i]*B[k-i] for i in range(k+1)),s.zeros(A[0].rows,B[0].cols)) for k in range(3)]
def add(A,B): return [a+b for a,b in zip(A,B)]
def scale(A,c): return [c*a for a in A]
def inv(A):
    R=A[0].inv()
    return [R,-R*A[1]*R,R*A[1]*R*A[1]*R-R*A[2]*R]
assert mul(A,inv(A))==[I,Z,Z]
assert mul(inv(A),A)==[I,Z,Z]
D=add([I,Z,Z],scale(mul(A,A),-s.Rational(1,256)))
D0,D1,D2=D
def powjet(D,k):
    out=[I,Z,Z]
    for _ in range(k): out=mul(out,D)
    return out
for k in range(0,9):
    B1=sum((D0**i*D1*D0**(k-1-i) for i in range(k)),Z)
    B2=sum((D0**i*D2*D0**(k-1-i) for i in range(k)),Z)
    B2+=sum((D0**i*D1*D0**(j-i-1)*D1*D0**(k-1-j) for i in range(k) for j in range(i+1,k)),Z)
    assert powjet(D,k)==[D0**k,B1,B2]
# Native SignScalar coefficients binomial(2k,k)/4^k; compare exact polynomial truncated projector.
K=7
rs=[Z,Z,Z]
for k in range(K): rs=add(rs,scale(powjet(D,k),s.binomial(2*k,k)/4**k))
P=scale(add([I,Z,Z],scale(mul(A,rs),s.Rational(1,16))),s.Rational(1,2))
Aeps=A[0]+t*A[1]+t*t*A[2];Deps=I-Aeps**2/256
P_eps=(I+Aeps/16*sum((s.binomial(2*k,k)/4**k*Deps**k for k in range(K)),Z))/2
assert all(s.expand(P_eps[i,j]).coeff(t,r)==P[r][i,j] for r in range(3) for i in range(2) for j in range(2))
print('PASS noncomm inverse, ordered double-strike power, native truncated projector jet')
