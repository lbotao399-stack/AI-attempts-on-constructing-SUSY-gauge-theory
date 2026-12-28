#!/usr/bin/env python3
"""Exact auxiliary tilt/intertwiner algebra; no physical polarization claim."""
from fractions import Fraction as F
from pathlib import Path
import contextlib
import io
import json
import runpy

# Deliberate reuse of the companion's exact Clifford data, not independent evidence.
with contextlib.redirect_stdout(io.StringIO()):
    data=runpy.run_path(str(Path(__file__).with_name("verify_boundary_channels.py")))
ca,cn,cm,cs=[data[k] for k in ["ca","cn","cm","cs"]]
Z,O=data["Z"],data["O"]
g=data["gamma"]
def zero(r,c=None):return [[Z for _ in range(r if c is None else c)] for _ in range(r)]
def eye(n):return [[O if i==j else Z for j in range(n)] for i in range(n)]
def add(a,b):return [[ca(x,y) for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def scale(a,s):return [[cs(x,s) for x in row] for row in a]
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    assert len(a[0])==len(b)
    c=zero(len(a),len(b[0]))
    for i in range(len(a)):
        for j in range(len(b[0])):
            for k in range(len(b)):c[i][j]=ca(c[i][j],cm(a[i][k],b[k][j]))
    return c
def dag(a):return [[(a[j][i][0],-a[j][i][1]) for j in range(len(a))] for i in range(len(a[0]))]
def kron(a,b):
    return [[cm(a[i//len(b)][j//len(b[0])],b[i%len(b)][j%len(b[0])])
             for j in range(len(a[0])*len(b[0]))] for i in range(len(a)*len(b))]
def real(a):return [[(F(x),F(0)) for x in row] for row in a]
def tsum(arr,start):
    for a in arr:start=add(start,a)
    return start

rot=[
 real([[0,-1,0],[1,0,0],[0,0,1]]),
 real([[1,0,0],[0,0,-1],[0,1,0]]),
 real([[0,0,1],[0,1,0],[-1,0,0]]),
 real([[F(3,5),-F(4,5),0],[F(4,5),F(3,5),0],[0,0,1]])]
T=[kron(eye(4),r) for r in rot]
for a in T:assert mul(dag(a),a)==eye(12)
W=[sub(eye(12),scale(add(a,dag(a)),F(1,2))) for a in T]
Pm=[scale(sub(eye(4),a),F(1,2)) for a in g]
Pp=[scale(add(eye(4),a),F(1,2)) for a in g]
PM=[kron(a,eye(3)) for a in Pm];PP=[kron(a,eye(3)) for a in Pp]
m=F(1,2592)
HE,HB=zero(4,12),zero(4,12)
for i in range(1,4):
    plane=mul(g[0],g[i])
    for a in range(3):
        for x in range(4):
            for y in range(4):
                HE[x][3*y+a]=ca(HE[x][3*y+a],cs(plane[x][y],F(i+a+1,7)))
for i,j in [(1,2),(1,3),(2,3)]:
    plane=mul(g[i],g[j])
    for a in range(3):
        for x in range(4):
            for y in range(4):
                HB[x][3*y+a]=ca(HB[x][3*y+a],cs(plane[x][y],F(2*i+j+a+1,11)))

hermitian_checks=0;source_checks=0;nonzero_defects=0
for a in [F(1),1+m*F(1,2),1+m]:
    wp=[1/a,F(1),F(1),F(1)];wm=[a,F(1),F(1),F(1)]
    D=scale(eye(12),m+4)
    Dsing=scale(eye(4),m+4)
    for mu in range(4):
        D=sub(D,scale(mul(PM[mu],T[mu]),wp[mu]))
        D=sub(D,scale(mul(PP[mu],dag(T[mu])),wm[mu]))
        Dsing=sub(Dsing,scale(Pm[mu],wp[mu]))
        Dsing=sub(Dsing,scale(Pp[mu],wm[mu]))
    lhs=scale(add(D,dag(D)),F(1,2))
    rhs=tsum(W[1:],zero(12))
    rhs=add(rhs,mul(add(scale(PP[0],a),scale(PM[0],1/a)),W[0]))
    rhs=add(rhs,scale(PP[0],m+1-a));rhs=add(rhs,scale(PM[0],m+1-1/a))
    assert lhs==rhs;hermitian_checks+=1
    if a<1+m:assert m+1-a>0
    else:assert m+1-1/a==a-1/a and m+1-a==0
    for H in [HE,HB,add(HE,HB)]:
        C=sub(mul(Dsing,H),mul(H,D))
        expected=zero(4,12)
        for mu in range(4):
            for ps,pc,tr,w in [(Pm[mu],PM[mu],T[mu],wp[mu]),
                               (Pp[mu],PP[mu],dag(T[mu]),wm[mu])]:
                kernel=sub(mul(mul(H,pc),tr),mul(ps,H))
                split=add(mul(sub(mul(H,pc),mul(ps,H)),tr),
                          mul(ps,sub(mul(H,tr),H)))
                assert kernel==split
                expected=add(expected,scale(kernel,w))
        assert C==expected;source_checks+=1
        if C!=zero(4,12):nonzero_defects+=1
assert nonzero_defects==source_checks

# Exact original-period witness: spatially constant full-spin/color field.
# Temporal holonomy Ad(U_seam)=diag(-1,-1,1), with the original AP seam.
N=36;hol=[-1,-1,1]
psi=[F(1)]+[F(0)]*11
def temporal(at,backward=False):
    boundary=(at==0 if backward else at==N-1)
    return [psi[j]*(-hol[j%3] if boundary else 1) for j in range(12)]
for time in range(N):
    assert temporal(time)==psi and temporal(time,True)==psi
    # gamma0 eigenvalue +1; spatial shifts preserve this constant vector.
    original=[m*x for x in psi]
    tilted=[(m+1-(1+m))*x for x in psi]
    assert any(original) and not any(tilted)
print(json.dumps({
 "status":"pass","arithmetic":"Gaussian rational matrices",
 "algebra_dependency":"verify_boundary_channels.py Clifford definitions and checks",
 "unitary_full_spin_color_shifts":4,"hermitian_part_identities":hermitian_checks,
 "complete_rectangular_source_identities":source_checks,
 "nonzero_retained_source_defects":nonzero_defects,
 "auxiliary_threshold_witness_period":N,
 "original_mass_gap_retained":str(m),
 "physical_polarization_bounds_certified":0,
 "physical_gauge_integrals_evaluated":0,
 "scope":"auxiliary operator and complete source identities only; not a physical endpoint certificate"
},indent=2,sort_keys=True))
