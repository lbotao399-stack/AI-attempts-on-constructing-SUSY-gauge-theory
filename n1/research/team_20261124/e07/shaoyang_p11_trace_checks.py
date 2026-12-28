"""Exact CPU checks for the temporal trace lemma; no interacting integration.

The one-dimensional arrays are embedded as spatially constant vectors on the
original N^4 thermal Wilson lattice, in one gamma_0=+1 spin component. Spatial
links are identity. Temporal transports are genuine rational SO(3) adjoints.
The general inequality itself is proved, not inferred from these checks.
"""
from fractions import Fraction as F
import json


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(a, x):
    return tuple(a * b for b in x)


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F())


def matvec(A, x):
    return tuple(dot(row, x) for row in A)


def transpose(A):
    return tuple(zip(*A))


def adjoint(q):
    w, x, y, z = map(F, q)
    assert w*w+x*x+y*y+z*z == 1
    return ((1-2*(y*y+z*z), 2*(x*y-w*z), 2*(x*z+w*y)),
            (2*(x*y+w*z), 1-2*(x*x+z*z), 2*(y*z-w*x)),
            (2*(x*z-w*y), 2*(y*z+w*x), 1-2*(x*x+y*y)))


def shifts(v, R):
    N = len(v)
    tv = [scale(-1 if t == N-1 else 1, matvec(R[t], v[(t+1) % N])) for t in range(N)]
    tdv = [scale(-1 if t == 0 else 1, matvec(transpose(R[(t-1) % N]), v[(t-1) % N])) for t in range(N)]
    return tv, tdv


def check(v, R, m=F()):
    N = len(v)
    tv, tdv = shifts(v, R)
    S = sum((dot(x,x) for x in v), F())
    E = sum((dot(sub(x,y),sub(x,y)) for x,y in zip(tv,v)), F())
    max_square = max(dot(x,x) for x in v)
    excess = max(F(), max_square-S/N)
    assert excess*excess <= S*E
    Dv = [sub(scale(1+m,x),y) for x,y in zip(v,tdv)]
    # Full Wilson accretivity on this invariant spin/spatial subspace.
    re_vdv = sum((dot(x,y) for x,y in zip(v,Dv)), F())
    assert re_vdv == m*S+E/2
    for q in (1, min(2,N), N):
        selected = sum(sorted((dot(x,x) for x in v), reverse=True)[:q], F())
        delta = max(F(), selected-q*S/N)
        assert delta*delta <= q*q*S*E
    return S,E,max_square


receipts=[]
I=adjoint((1,0,0,0))
R1=adjoint((F(3,5),F(4,5),0,0))
R2=adjoint((F(5,13),0,F(12,13),0))
R3=adjoint((F(8,17),0,0,F(15,17)))
for N in (3,6,12,24,48,96):
    configs=[[(F(((7*t+3*j+5) % 17)-8,11)) for j in range(3)] for t in range(N)]
    matrices=[(I,R1,R2,R3)[t % 4] for t in range(N)]
    for mass in (F(-1,2592),F(),F(1,2592)):
        S,E,M=check(configs,matrices,mass)
    # A low-D-norm rational AP ramp, not claimed to be spectrally band-limited.
    ramp=[(1-F(2*t,N),F(),F()) for t in range(N)]
    S,E,M=check(ramp,[I]*N)
    b=F(4,N)
    assert E <= b*b*S  # D norm = forward gradient norm in this subspace.
    assert E <= 2*b*S
    excess=max(F(),M-S/N)
    assert excess*excess <= 2*b*S*S
    receipts.append({'N':N,'ramp_norm_squared':str(S),'ramp_gradient_squared':str(E),'b':str(b),'trace_check':'exact pass'})

# Original AP holonomy that cancels on the e1 color line, for odd N.
# U0=(0,0,0,1) in quaternion convention; Ad(U0)=diag(-1,-1,1).
Rhol=adjoint((0,0,0,1))
for N in (3,9,27):
    v=[(F((-1)**t),F(),F()) for t in range(N)]
    S,E,M=check(v,[Rhol]*N,F(1,2592))
    assert E == 0 and M == S/N
    # Every spin component gives Dv=m v, H^2 v=m^2 v, so P_b v=v for b>=m.
    tv,tdv=shifts(v,[Rhol]*N)
    assert tv == v and tdv == v

# The central difference cannot replace the positive Wilson difference energy.
N=9
v=[(F((-1)**t),F(),F()) for t in range(N)]
tv,tdv=shifts(v,[I]*N)
central=[scale(F(1,2),sub(x,y)) for x,y in zip(tv,tdv)]
wilson=[sub(x,scale(F(1,2),add(y,z))) for x,y,z in zip(v,tv,tdv)]
assert all(x == (F(),F(),F()) for x in central)
assert wilson == [scale(2,x) for x in v]

print(json.dumps({'trace_and_accretivity_checks':receipts,
 'holonomy_saturation_N':[3,9,27],
 'central_difference_negative_control':{'N':9,'central_derivative':'zero','wilson_eigenvalue':2},
 'scope':'Exact finite algebra on original thermal Wilson reducing vectors; no gauge integration, no asymptotic proof from samples.'},indent=2))
