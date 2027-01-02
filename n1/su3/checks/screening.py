"""Transverse subtraction and log coefficients in the Wilson metric."""
import sympy as s
import numpy as np
from finite import close, eye, gamma

u,v,q = s.symbols("u v q")
T2 = 2*6+4*s.Rational(3,2)
assert T2==18
def transfer(a):
    return 2*T2*(4*u*u+q*q+4*a*u*q)/(1+2*q*(u if a else v)+q*q)

def coefficient(x):
    return s.expand(s.diff(x,q,2).subs(q,0)/2)

matter = coefficient((transfer(0)-transfer(1))/2)
gauge = T2*(coefficient(-4*u*u/(1+2*q*v+q*q))-4)
assert s.expand(matter-T2*(16*u*u*v*v-16*u**4+8*u*u)) == 0
def average(x):
    return sum(z*s.rf(s.Rational(1,2),i//2)*s.rf(s.Rational(1,2),j//2)/s.rf(2,(i+j)//2)
               for (i,j),z in s.Poly(x,u,v).terms() if (i|j)%2==0)

assert average(matter)/8==s.Rational(3,2)
assert average(gauge)/8==-s.Rational(33,4)
assert -s.Rational(4,3)*average(gauge+matter)/8==9
# Check the spin numerator at two signed transfers on the all-AP mesh.
for n in (8,12,32):
    k = 2*np.pi/n
    p = np.array([.5,1.5,-.5,-1.5])*k
    for a in (0,1):
        for sign in (1,-1):
            t = sign*k
            D = 1j*np.array(gamma)[:,:2,:]
            A = 2*p[1]*eye(2)+t*D[a] @ D[1].conj().T
            close(np.trace(A @ A.conj().T),2*(4*p[1]**2+t*t+4*(a==1)*p[1]*t))
            assert np.min(abs(p+t*eye(4)[a])) >= k*.49
print("SU(3) Gram screening 3/2, gauge -33/4, conventional b0=9")
