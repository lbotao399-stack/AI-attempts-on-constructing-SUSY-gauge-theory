# Rotation on every coincident polynomial list

## Removing the dependence on the common point

Use $D$ of [the one-position integration](inversion.md)
on the nested centered representatives of
[the plateau calculation](plateaux.md), in all
the lifted frames. Denote by $u v$ the action
of $u\in\operatorname{Spin}(4)$ on such a list
$v$, using $D$ on the fields and pullback by
$u^{-1}$ on their joint profile. It preserves
the filtration, signed lifts, diagram and
component transport, the reference axial
operations and the reflection intertwiner.
This follows by conjugating the local stress
action, using the neutral stress and its
symmetric reflected representative. Individual
return sectors can transform with their rank
characters as in [the component identities](reduction.md).

For a skew generator $X$ write $A_X$ for
the infinitesimal list action. In plane
$\rho,\sigma$ it is the sum of the spin
actions minus the test rotation
$\sum_{\substack{i\\\mathrm{positions}}}
(x_{i\rho}\partial_{i\sigma}-x_{i\sigma}\partial_{i\rho})$.
Let $m_X$ be the enclosing angular stress.
Then for the original completed product there is
a rule with **constant** coefficients,
$$
           m_X T(v)-T(A_X v)=T(\mathcal B_X v).                    \tag{1}
$$
The rule on the right acts on one nonsingleton
subset $A$ at a time, as in (1) of
[the plateau proof](plateaux.md), with
$\Delta_{\rm out}+k\le w_A$.

To check it insert the divergence on $x_{0\rho} f$
in column $\sigma$ minus exchange. The undifferentiated
profile on the tensor cancels by exact symmetry.
The extra normal coordinate at the root leaves
either the translation rule on the test multiplied
by $y_\rho$ at the common point, or a constant
with one derivative already spent. In the orbital
test use $x_{i\rho}\partial_{i\sigma}=
\partial_{i\sigma}x_{i\rho}$ as operators. Apply
the derivative rule of the proof of (2) there
to the multiplied test, splitting
$x_{i\rho}=y_\rho+(x_{i\rho}-y_\rho)$ on each
incident set. The second part contributes only
when hit once, with
$$
 d^A_{j,\lambda}(x_{i\rho}-y_\rho)
       =\delta_{\lambda\rho}(\delta_{ij}-m_j/m_A)
$$
in the orthonormal coordinate frame, with
$m_j$ the inherited position multiplicity.
The first part sums to the full translation
rule on the same multiplied test. Thus its
cancellation occurs **before** taking profile
derivatives inside an output label. The exchanged
component gives the same cancellation. Each
remaining constant has spent one derivative
out of $w_A+1$. The intrinsic one-point action
cancels the singleton remainder by the
[separated identity](surface.md). This proves
(1) with the given bound, including all terms
arising from derivatives on a mixed central
argument. The proof uses the full actual
equation rank, including the symmetric cubic
on type $A$ and all ordered tensor slots.

## One local change for all positions

For local maps $Z_A$ of the indicated degree
take $\widehat Z$ to be their graded partition
operation as in (5) of [the reduction](reduction.md).
Use the identity on singletons, omit integrated
numbers, and take zero on any nonsingleton with
a numerical input. By refinement these operations
compose. The weighted normal formulas there
show that degree and support are preserved.
At length $n$ the full-merge coefficient of a
composition is the sum of those two coefficients
and terms of lower lengths. This gives the two-sided
inverse recursively. On positive separation the
operations factor over the two groups since a
crossing block has empty diagonal support.

A one-subset operation is obtained by differentiating
a family of these changes at identity. The same
holds after conjugating the family or differentiating
$\widehat Z^{-1}u\widehat Z u^{-1}$ since rotations
act linearly on the normal jets. Therefore for
$T'=T\widehat Z$ the new difference rule is
$$
      \mathcal B'_X=\widehat Z^{-1}
                    (A_X+\mathcal B_X)\widehat Z-A_X.              \tag{2}
$$
The single exterior shell is unchanged in this
calculation because it is separated and the
singleton change is the identity.

Assume the differences already vanish through
length $n-1$ for $T'$, starting at $n=2$. At
length $n$ only the full merger $B'_X$ remains.
Use the right action $\rho_u C(v)=u^{-1}C(uv)$
on this finite coefficient space for each fixed
list of tops and multiplicities. Along a piecewise
smooth path from 1 to $u$ set $X(t)=\dot u(t)u(t)^{-1}$.
For a separated exterior product $W$ of single
representatives differentiate
$\omega(T'(u(t)v)\,u(t)W)$ on the reference.
Compact test continuity justifies differentiation.
Split the zero total angular action (3) of
[the enclosing estimate](surface.md) at each
parameter. Its action on $W$ is ordinary. Pull
the remaining single output back by separated
rotation covariance, which follows from that
same identity by integration along the path.
Thus
$$
 \begin{aligned}
 \omega(T'(uv)\,uW)-\omega(T'(v)W)
            &=\omega(T(J_u(v))W),\\
 J_u&=-\int_0^1 \rho_{u(t)}B'_{X(t)}\,dt .
 \end{aligned}                                                     \tag{3}
$$
The number is included by empty $W$. The
[detecting systems](reduction.md) give path
independence and continuity of the coefficients,
since the left side has these properties.
Composition gives
$J_{gh}=J_h+\rho_h J_g$. With normalized Haar
measure and $C_n=\int J_g\,dg$ one has
$J_h=C_n-\rho_h C_n$. Insert $+C_n$ at length
$n$ alone before $T'$. The change on the left
of (3) adds $\rho_u C_n-C_n$ and therefore
cancels it. Differentiate again and detect to
obtain zero in (2) as a local coefficient. By
[the uniform transfer](reduction.md) this is
the identical rule in the physical integral,
also beside its admitted separated exteriors.
The whole construction uses the
[local coefficient average](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/covariant.md),
at no stage an average of two separated products
with a shared random rotation.

On the proper signed group $J_h=0$ by the original
exact symmetries, so $C_n$ preserves them. The
reflected relation
$J_{\vartheta g\vartheta^{-1}}(\vartheta v)
=\vartheta J_g(v)$ follows by reversing the exterior
on both sides of (3) with the same sign. Haar
integration preserves it. Charge, real structures,
permutation signs and restrictions to smaller
tops and lists hold by uniqueness of detection.
Use the same operation on every occurrence of
a given incident set at that length. Continue
with the next length, giving a finite composition
on every finite list.

## The original source coordinates

For arbitrary original labels first use
$\widehat U$ of (5) of [the reduction](reduction.md).
Then the covariant coordinates and the action
on the original evaluation are
$$
 \begin{aligned}
 T^\circ&=T\widehat Z,&
       m_X T^\circ(v)&=T^\circ(A_X v),\\
 T(v)&=T^\circ(\widehat Z^{-1}\widehat U v),&
 \omega(T(v))&=
       \omega(T(\widehat Z u\widehat Z^{-1}\widehat U v)).
 \end{aligned}                                                     \tag{4}
$$
The last identity holds on the physical law by
(3) of [the surface proof](surface.md) and the
new local rule. On representatives this is a
representation by conjugation. On original
presentations equality means equality of
insertions after keeping every contact of
$\widehat U$, including those of a null field.
The map $\widehat U$ restricts to the identity
on the representatives. A shift of the singleton
mean between the reference and the physical
evaluation intertwines the same rotations as
proved in [the plateau calculation](plateaux.md).
The changes act continuously on Schwartz tests
by restriction to linear diagonals and integration
in omitted variables with arbitrarily many
extra decay powers. The identity extends by
density. Translation commutes with the changes
since every coefficient is constant in physical
position. The underlying convolution weight
and kinetic data have no additional anisotropic
parameter. Every angular discrepancy allowed
on the low conserved tensors has been tested in
[the local tensor proof](multiplet.md) and
[the spectral argument](one_rotation.md). On
higher labels the finite one-field changes
and the local corrections in (4) account for
all source mixing.

In a strict half the map $[v]^\circ\mapsto
[\widehat Z v]$ is isometric by the reflection
law and factorization on a positive gap. It is
onto by (4), without enlarging supports. One
can take unit initial multiplicities in the
span, since changing them leaves the original
products unchanged and affects only shorter
lists in the correction. Induct on length using
(4). This isometry transports translations
and every separated shell together with its
one-subset rule conjugated by $\widehat Z$.
Reflection positivity for an arbitrary oriented
hyperplane follows by proper rotation to the
time axis. The reflection is independent of
the chosen rotation since the tangential spin
action intertwines that reflection. This proves
the statement on polynomial distributions,
including ordinary derivatives and every
compatible contact extension. Observed paths
and their corners require their own action.
