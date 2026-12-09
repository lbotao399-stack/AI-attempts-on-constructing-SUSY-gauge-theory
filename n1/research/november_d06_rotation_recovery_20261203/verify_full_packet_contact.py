"""D06 R100 exact finite identities; unrelated to uniform interacting estimates."""
from itertools import combinations
from sympy import (Matrix, Rational as F, Symbol, diff, eye, expand, factor,
                   integrate, pi, simplify, sqrt, zeros)


def check_zero(a):
    if isinstance(a, Matrix):
        assert a.applyfunc(simplify) == zeros(a.rows, a.cols), a
    else:
        assert simplify(a) == 0, a


def compound(a, j):
    ids = list(combinations(range(a.rows), j))
    return Matrix([[a.extract(i, k).det() for k in ids] for i in ids])


def dg(a, j):
    return compound(eye(a.rows) + t*a, j).diff(t).subs(t, 0)


t = Symbol("t", real=True)
# B=S^2>0; H=S^-1 f S^-1 rank 2; off-diagonal, noncommuting,
# strictly positive Gibbs density from a different transfer on each exterior power.
S = Matrix([[3, 1, 0], [1, 3, 1], [0, 1, 2]])
B = S*S
E = Matrix([[1, 0], [0, 1], [0, 0]])
P = E*E.T
H = S.inv()*P*S.inv()
assert B*P != P*B and H.rank() == 2
b0 = F(1, 5)
check_zero(H**2 - b0*H - S.inv()*E*(E.T*B.inv()*E-b0*eye(2))*E.T*S.inv())
X = Matrix([[4, 0, 1], [0, 3, 1], [1, 1, 3]])
assert X.is_positive_definite and X*H != H*X
Z = Z1 = Z2 = M2 = Qtrace = 0
for j in range(4):
    Smi = compound(S.inv(), j)
    relative = Smi*compound(B+t*P, j)*Smi
    A, Q = dg(H, j), dg(H**2, j)
    check_zero(relative.subs(t, 0)-eye(relative.rows))
    check_zero(relative.diff(t).subs(t, 0)-A)
    true_jet = relative.diff(t, 2).subs(t, 0)
    check_zero(true_jet - A**2+Q)
    if j == 2:
        assert true_jet != zeros(3) and Q != zeros(3) and Q != b0*A
    rho = compound(X, j)**3
    Z += rho.trace()
    Z1 += (rho*A).trace()
    Z2 += (rho*true_jet).trace()
    M2 += (rho*A**2).trace()
    Qtrace += (rho*Q).trace()
assert Qtrace>0
check_zero(M2/Z-(Z1/Z)**2-(Z2/Z-(Z1/Z)**2)-Qtrace/Z)
print("all 4 exterior powers: noncommuting finite matrix source, genuine second jet, thermal contact OK")

# Coherent offdiagonal two-time weights for a complex source and its adjoint.
# Cross terms need not cancel in a single lobe/spectral transition.
from sympy import I, conjugate
C = Matrix([[0, 1+I], [1-I, 3]])
D = Matrix([[1, 2-I], [2+I, -1]])
U, V = C+I*D, C-I*D
assert U.conjugate().T == V and U*V != V*U
for i in range(2):
    for j in range(2):
        norm = lambda a: expand(a*conjugate(a))
        check_zero(norm(C[i,j])+norm(D[i,j])-(norm(U[i,j])+norm(V[i,j]))/2)
assert norm(U[0,1]) != norm(V[0,1])
print("non-selfadjoint coherent two-source polarization and unequal reversed weights OK")

x, k, v, y, r, q = [Symbol(i, real=True) for i in "xkvyrq"]
# The prolate angular ratio and volume Jacobian specialized before integration.
check_zero(2*r*q+r**2+q**2-k**2-(r+q)**2+k**2)
full = 3/(2*(2*pi)**3) * integrate(pi*(x*x-k*k),(x,k,v))
check_zero(full - (v-k)**2*(v+2*k)/(16*pi**2))
check_zero(integrate(full.subs(v,1)*4*pi*k*k/(2*pi)**3, (k,0,1))-1/(480*pi**4))
r0, q0 = (x+y)/2, (x-y)/2
integrand = (r0*q0)**2+(r0**2+q0**2-k**2)**2/4
avg = integrate(integrand.expand(),(y,-k,k))/(2*k)
check_zero(avg-(2*x**4-4*k*k*x*x+F(46,15)*k**4)/16)
J = v**5/20 - k*k*v**3/6 + F(23,60)*k**4*v - F(4,15)*k**5
check_zero(J.subs(v,k))
check_zero(diff(J,v)-2*avg.subs(x,v))
check_zero(diff(J,v)-(v*v-k*k)**2/4-F(2,15)*k**4)
print("full cubic, local integral 1/(480*pi^4), scalar threshold Jacobian and primitive OK")

# Positive kernel: exact rational lattice momenta from circle parametrization.
def row(params):
    params = list(map(F, params))
    b=1+sum(2*p*p/(1+p*p) for p in params)
    s=Matrix([2*p/(1+p*p) for p in params])
    S2 = s.dot(s)
    u = (1+b*b+S2)/(2*b)
    z = sqrt(u*u-1)
    c, d, v=(b-u)/(2*b*z), 1/(2*b), s/(2*b*z)
    check_zero(v.dot(v)+c*c-d*d)
    return c,d,v
rows=[row([F(1,3),0,0]), row([0,F(-1,3),F(2,5)]),
      row([F(2,7),F(1,5),F(-1,2)])]
for c,d,vv in rows:
    for C,D,ww in rows:
        W = 6*(d*D+vv.dot(ww)-c*C)
        check_zero(W*(d*D)/3-((D*vv+d*ww).dot(D*vv+d*ww)+(D*c-d*C)**2))
        assert simplify(W).is_nonnegative is True
print("unit-row identity and nonnegative full kernel for 9 exact lattice momentum pairs OK")
