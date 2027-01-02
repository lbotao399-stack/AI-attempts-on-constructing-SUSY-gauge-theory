"""Octet Wilson Hessian and ordered variations on a repeated grid edge."""
from finite import col, su3, close, np
from functools import reduce
from operator import matmul

T = -1j*col
assert not np.allclose(T[0]@T[0], -np.eye(3)/6)
close(sum(T@T), -4*np.eye(3)/3)
for k in range(20):
    P, V = su3(.5), su3(.8)
    for s in [1,-1]:
        def w(t, a):
            d,B = np.linalg.eigh(1j*a)
            x = (B*np.exp(-1j*t*d))@B.conj().T@P
            return -2*np.trace((x if s==1 else x.conj().T)@V).real
        dt = 0.002
        h = sum(w(dt,a)+w(-dt,a)-2*w(0,a) for a in T)/(8*dt**2)
        close(h, -w(0,T[0])/6, 2e-7)

def lifted(edge, v, t):
    d,B = np.linalg.eigh(1j*v)
    E = (B*np.exp(-1j*t*d/len(edge)))@B.conj().T
    P, out = np.eye(3), []
    for U in edge:
        out.append(P.conj().T@E@P@U)
        P = P@U
    return out

for n in [1,3,9,27]:
    edge = [su3(1) for _ in range(n)]
    prod = lambda e: reduce(matmul,e)
    for a,b in [(T[0],T[1]),(T[3],T[7])]:
        t = 0.001
        h = sum(j*k*prod(lifted(lifted(edge,a,j*t),b,k*t))
                for j in (-1,1) for k in (-1,1))/(4*t**2)
        close(h, b@a@prod(edge), 1e-7)
print("forces: 40 oriented Hessians, 8 ordered lift pairs")
