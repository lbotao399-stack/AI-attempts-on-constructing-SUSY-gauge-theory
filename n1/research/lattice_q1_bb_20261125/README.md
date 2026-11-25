# A lattice probe for the Q1(bb) collision term

Scope: exact finite-spacing Ward insertion and a free-symbol kinematic check.
No one-loop lattice coefficient, SUSY restoration, or construction score is
claimed. The existing thermal SU(2) Wilson–Majorana action is a pure N=1
vector-multiplet pilot. It does not contain the three adjoint chiral
multiplets needed for the full N=4 result.

## Continuum target and a null test that matters

Li–Liu–Chang [arXiv:2611.24160, §6, (6.1)–(6.2)](https://arxiv.org/pdf/2611.24160)
identify the contact as a defect of the **pointwise** product. Their
quantum product has a compensating correction. The component expression
and physical letter dictionary are in [Budzik–Kulp, (97), (112), (126)](https://arxiv.org/html/2512.07771).
Use the normalization of the reference appropriate to the matching scheme,
not the bare coefficient of a current-divergence graph.

Let b be the highest-weight curvature component, and let l_d denote
the corresponding dotted chiral gluino (the physical letter for the
d-th holomorphic derivative of c). Write D1,D2 for the projected
covariant derivatives with the undotted index fixed. Then the vector
part of the color-singlet target is proportional to the local spinor
component V_d = tr((D1 l_d)(D2 b) - (D2 l_d)(D1 b)).
For T_a = -i sigma_a/2, f_ACD f_ACE summed on A,C is 2 delta_DE.
The two vector terms of (97) add in this trace projection: interchanging
the dotted derivative indices changes sign, with no Grassmann sign
from commuting the even b with the odd l. Conversion between the
component contraction and the fundamental trace supplies its own sign
and factor tr(T_a T_b) = -delta_ab/2; the full physical coefficient is
not inferred here.

In the continuum, [D1,D2] acts by the bracket with a multiple of b.
Consequently the exact local identity is

    V_d = d1 tr(l_d D2 b) - d2 tr(l_d D1 b),

since tr(l_d [D1,D2]b) vanishes. Do not quotient by total derivatives:
the target is a local operator. In a setting that permits a zero-transfer
projection, that projection kills the vector benchmark. The thermal
box instead requires the fermionic insertion to carry antiperiodic
frequency, so a literal constant source is not allowed. In either case
use nonexceptional external momenta; smooth continuum total-derivative
algebra is not an exact finite-spacing covariant product rule.

## Exact lattice input

Use the existing clover F, odd variation Q_xi and full breaking B of
[the Wilson Ward packet](../stage30_20261124/wilson/ward/current_and_ward.md),
(4), (15), (19)–(20). Fix a complex spinor frame and the corresponding
linear projection b_a of a^(-2) F. For a path from x to y, write P
for the transporter from y to x and set

    O_a(x,y) = -2 tr(b_a(x) P b_a(y) P^(-1)).
    K_xi = (Q_xi P) P^(-1).

This is a color-singlet transported point split. One can symmetrize
over the two orientations or lattice rotations after fixing the
spin projection. At the unrenormalized level its exact variation is

    Q_xi O_a = -2 tr(
        (Q_xi b_a(x)) P b_a(y) P^(-1)
      + b_a(x) P (Q_xi b_a(y)) P^(-1)
      + b_a(x) [K_xi, P b_a(y) P^(-1)] ).

For each oriented link factor L_j in P, add the adjoint transport
by L_1 ... L_(j-1) of (Q_xi L_j)L_j^(-1). This last tangent is v
for a positive edge and -Ad(U^(-1)) v for a negative edge.
The same oriented substitutions differentiate every clover loop.
The closed trace and the variation are gauge invariant because the
tangents at the two endpoint frames transform by adjoint action.

Take an odd, gauge-invariant separated spectator X built from a
transported field-strength–gluino pair; choose the opposite chiral
gluino polarization paired by the propagator, or use the full four
spinor components before projecting. The exact Ward functional is

    <(Q_xi S_total) O_a X> - <O_a Q_xi X> = <(Q_xi O_a) X>.

Here Q_xi S_total includes both the current divergence and the entire
Wilson breaking. This identity uses the zero Haar/Berezin divergence
already established for the existing variation. It is valid also as
an unnormalized identity. The terms with two or four fermions can be
evaluated with the existing ordered Pfaffian source polynomial,
including the four-fermion term from the cubic action variation.
The lattice-scale contact subtraction is not obtained by discarding
the transporter term or dropping a Wilson breaking insertion.

A bare Leibniz-defect built by subtracting exactly the three terms
displayed above vanishes identically. That null result is required:
the continuum effect compares **matched composite prescriptions**,
not the product rule for the bare change of integration variables.
Before interpreting a nonzero one-loop result, fix the current
normalization, the two-insertion and single-letter counterterms, the
separated-spectator contact, the EOM basis and the finite normal-product
conversion. Compare the order g^2 mixed response with the matched
tree response and use a second split or orientation to check the
conversion. At fixed physical external momenta track the cutoff a
and split length independently, e.g. a much smaller than the split
before the collision limit. A gauge-fixed amputated implementation
must check it against the gauge-invariant Ward functional and retain
its own gauge-fixing and ghost terms. No equality to a full N=4
coefficient follows from a pure N=1 vector calculation.

## Exact free-symbol control (Python 3, standard library)

At trivial links the central derivative in the chosen frame has
symbol (i sin p1 - sin p2, i sin p3 - sin p4) in lattice units.
With a same-color gluino mode p and a gauge mode q, the proposed
vector tensor contains the wedge of these symbols times the clover
curvature amplitude. Choose the sign convention in which the
curvature is F13 + i F14 + i F23 - F24. With q along direction 3
and polarization along direction 1 its free clover value is
-i sin q3, from the two forward and two backward plaquette
differences. This tests a nonzero kinematic channel, not the
dynamical coefficient. The antiperiodic fermion frequency pi/2 is
allowed at temporal extent six; choose spatial extents divisible
by four.

~~~python
from itertools import product

# SU(2), T_a=-i sigma_a/2
def eps(a,b,c):
    return ((b-a)*(c-a)*(c-b))//2
for d,e in product(range(3),repeat=2):
    assert sum(eps(a,c,d)*eps(a,c,e) for a,c in product(range(3),repeat=2)) == 2*(d==e)

# Components are multiples of pi/2. Lt=6 gives an antiperiodic p4=pi/2.
def s(k):
    return (0,1,0,-1)[k%4]
def symbol(p):
    return (1j*s(p[0])-s(p[1]),1j*s(p[2])-s(p[3]))
def wedge(p,q):
    a,b=symbol(p)
    c,d=symbol(q)
    return a*d-b*c
p=(1,0,0,1)
q=(0,0,1,0)
# Plane (D1+iD2,D3+iD4); only A1 is turned on for q along axis 3.
b_clover=-1j*s(q[2])
assert wedge(p,q)==-1
assert b_clover*wedge(p,q)==1j

# Opposite momenta are a formal periodic/infinite-volume control.
for p in product(range(4),repeat=4):
    assert wedge(p,tuple(-k for k in p))==0
print("SU(2) color trace, thermal nonzero-transfer probe, opposite-momentum null verified")
~~~

Next: compute the bare mixed tree response in the Ward functional
with all endpoint and transporter diagrams, then fix the
subtraction conditions before summing the order g^2 diagrams.
