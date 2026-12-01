# Signed C14: Pfaffian orientation on all adjoint-flat thermal fields

**Scope.** The original finite-volume adjoint SU(2) Wilson–Majorana stencil, with the original antiperiodic fermion-time sign and oriented Pfaffian calibrated positively at large positive bare mass. No field is omitted from the physical integral. The result is a pointwise sign theorem on a restricted part of the compact field space, not a bound on the sign ratio for its entire measure.

## Thermal shifts without a choice of logarithm

Use the [pinned Wilson stencil and signed shifts (W2, 72cd7b4a)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md) and the [same physical antiperiodic transfer interval](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L18-L38). Assume that **every adjoint plaquette is the identity**. The unitary shifts on site-color space commute: reversing two adjacent moves differs by the transported plaquette, and the unchanged thermal sign is a flat central sign on these local squares. Hence the commuting shifts have a common unitary basis with joint eigenphases $p_\mu$ without forcing any particular holonomy or fundamental gauge representative. This includes thermal phases that cancel the antiperiodic sign in some color directions.

Set $u_\mu=1-\cos p_\mu$ and $W=\sum_\mu u_\mu$. The four-spin Wilson symbol on each joint site-color mode is $m+W$ plus $i\sum_\mu \gamma_\mu \sin p_\mu$, with Euclidean Hermitian Clifford generators. For this mode,
$$
 b(p,m)=(m+W)^2+\sum_\mu\sin^2 p_\mu
 =m^2+2(1+m)W+2\sum_{\mu<\nu}u_\mu u_\nu .
$$
The spin determinant is $b(p,m)^2$ and the spin singular value is $\sqrt{b(p,m)}$. For $m\ge-1$ the latter is at least $|m|$ uniformly in the holonomies, period and volume.

Let $Q(m)=\prod_p b(p,m)$, over all joint site-color modes with multiplicity. This is monic, its square is $\det D_W(m)$, and it agrees with the calibrated oriented Pfaffian as a polynomial: the latter has the same square after fixing the constant charge-conjugation convention, and its positive leading coefficient chooses $+Q$. In particular the **full** Pfaffian is nonnegative at every real $m$ on this flat class, and strictly positive throughout the negative window in question. At $m=0$, the only zeros come from $W=0$, and every such joint mode contributes $b=m^2$, an even order to the Pfaffian. A canceled thermal seam is not a counterexample to the sign statement.

This does not require fundamental plaquettes to equal identity. A single fundamental link $-I$, with all others $I$ on a torus of periods at least three, gives six incident fundamental plaquettes $-I$ and identity adjoint transport on every link. Thus a Wilson-action rough flag need not flag a fermion sign defect. More generally, adjoint shifts commute under the stated adjoint-flat hypothesis whether or not selected fundamental holonomy lifts commute.

## Immediate nonflat safe tube at fixed nonzero mass

At fixed $-1\le m<0$, suppose a real compact configuration admits a common gauge frame with every oriented adjoint link within operator distance $\varepsilon<|m|/8$ of an adjoint-flat comparison, with the same spin signs. Each of the eight Wilson hops has a unit-norm spin projector, so the full matrix difference has operator norm at most $8\varepsilon$. The straight interpolation of the two real Majorana skew matrices, with the same charge-conjugation convention, corresponds to the linear interpolation of the Wilson operators and stays invertible by the flat singular gap. It need not be a path of gauge fields. Continuity therefore preserves the positive oriented sign at the target physical field. This gives a sufficient tube, shrinking to zero at $m=0$; it does not say that arbitrary compact fields, or the broad W5 conditional measure, satisfy it. A local side-9 gauge replacement does not justify a global common-frame norm bound.

At the physical normalization the remaining question is still the original negative contribution $2Z_-/Z$. The lemma localizes possible negative values to the complement of this tube, but does not estimate that complement. At fixed $m$, one sufficient next estimate is a bound for the absolute Pfaffian contribution outside the tube relative to $Z$; replacing $Z$ by $Z_{\mathrm{abs}}$ would not discharge this requirement.

## Exact controls

This Python 3 check tests the expansion and mass gap on a Cartesian set of valid rational cosines, the nonvacuous canceled-phase zero, and the six rough fundamental plaquettes of the center-link fixture. The proof above is not restricted to the enumerated phases.

~~~python
from fractions import Fraction as F
from itertools import product

cosines = (F(-1), F(-3,5), F(0), F(3,5), F(1))
masses = (F(-1), F(-1,2592), F(0), F(1,2592))
assert all(
    (m+sum(u))**2 + sum(1-c*c for c in p)
    == m*m + 2*(1+m)*sum(u) + 2*sum(u[i]*u[j] for i in range(4) for j in range(i+1,4))
    >= m*m
    for m in masses
    for p in product(cosines, repeat=4)
    for u in [tuple(1-c for c in p)]
)
# Two affected adjoint colors, each with a joint zero phase (hence m^4).
assert [(m*m)**2 for m in (F(-1,2592), F(0), F(1,2592))] == [
    F(1,2592)**4, 0, F(1,2592)**4
]
def step(x, axis):
    return tuple((v + (j == axis)) % 3 for j,v in enumerate(x))
def link(x, axis):
    return -1 if x == (0,0,0,0) and axis == 0 else 1
faces = [
    link(x,i)*link(step(x,i),j)*link(step(x,j),i)*link(x,j)
    for x in product(range(3), repeat=4)
    for i in range(4) for j in range(i+1,4)
]
assert faces.count(-1) == 6 and set(f*f for f in faces) == {1}
print('2500 exact symbol checks, even thermal zero, 6/486 center faces')
~~~

Observed: 2500 exact symbol checks, even thermal zero, 6/486 center faces.
