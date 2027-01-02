# The charged surface in the equal-chirality bracket

OpenAI Codex, 2027-01-01. F09. We use the
[equal-chirality surface test](../../research/overlap_adjoint_20261205/overlap_sector_flux_dec26.md)
with [tensor (5)](tensor.md), [filter](filter.md) and
[momentum](momentum.md). The two nonzero axial charges
of the mass labels are opposite modulo six. Their
possible expectations in a pure phase are retained.

## 1. Both projections

Use $v^\mu=t^\mu$ and $e=\epsilon$ on the undotted
side and $v^\mu=(t^\mu)^t$, $e=\dot\epsilon$ on
the dotted side. In each case use $a,b,c$ for indices
in that two-space and $d$ for the other. Write
\[
 L^{\mu\nu}_{ab}=\tfrac12\sum_{cd}
       \overline{v^\mu_{cd}}
        (e_{bc}v^\nu_{ad}+e_{ac}v^\nu_{bd}).
\]
It is symmetric in $a,b$ and antisymmetric in $\mu,\nu$:
the sum of the two vector orders in
$v^\nu(v^\mu)^*$ is $2\delta_{\mu\nu}1$ by the
Clifford relation, and $e_{ba}+e_{ab}=0$. In particular
$L^{44}=0$. The three $L^{4j}$ are independent
symmetric matrices, since multiplication of the
three traceless Pauli matrices by the alternating
matrix is invertible on this space. See
[the spinor check](../checks/filter.py).

Take $(T,X,\Phi,\lambda)$ to be
$(\mathcal Q,X,\bar\varphi,4r/3)$ or
$(\overline{\mathcal Q},\bar X,\varphi,4\bar r/3)$
respectively with the parameters of tensor §3.
At every finite radius, in the physical normalization,
\[
      \{T_a,X_b(R)\}
       =\lambda\sum_{j=1}^3 L^{4j}_{ab}
                (\partial_j\Phi)(h_R)
       =-\lambda\sum_j L^{4j}_{ab}
                \Phi(\eta_R\otimes\partial_j\chi_R).                \tag{1}
\]
For the first case invert the vector index of
$Q_a J_{cd b}$ in tensor (5) with $\overline{v^\mu}/2$.
The coefficient $-k/2=2r/3$ is multiplied by two
for the physical row and current. On the mirrored
side the coefficient is $2\bar r/3$ before this
multiplication. The one-field formula in locality
(3) transfers to the selected phase by phase (2).
There is no time derivative in (1). This is an
operator identity independent of any imposed falloff
of the scalar field.

Also let $R'$ have a plateau containing the entire
localization of $X_b(R)$ with the margin in plateau
§2. Replacing $T_a$ on the left of (1) by $X_a(R')$
leaves it unchanged, by that exact bracket. There
is no restriction on which radius is first in the
product. If the large one belongs to $b$ instead,
apply the same argument with exchanged indices.

## 2. Removal and the specified sector

The derivative in (1) kills the possible constant.
On the vacuum, (1) has graph norm at any fixed order
bounded by
\[
                     C R^3(d^2+R^{-2q}),
          \qquad d=R^{-q},\qquad q=p+5 .
\]
Indeed on the low-energy part of filter (1) the
momentum factor gives at most $d$ and the square
root of the even spectral bound gives another $d$.
Above it use the fixed Schwartz factor and polynomial
growth. Zero invariant energy was separated before
this estimate, and massless states of positive energy
are included. By the last expression in (1), the
surface commutes with every fixed local polynomial
at large radius. Move that polynomial through and
use its energy graph bound. This proves convergence
to zero in every graph norm on $\mathcal D_{\rm loc}$.

Taking (1) to the limit, or using the nested formula
and domains (4), proves
\[
 \{\mathcal Q_\alpha,\mathcal Q_\beta\}=0,\qquad
 \{\overline{\mathcal Q}_a,\overline{\mathcal Q}_b\}=0
\]
as operator products there, also on $\mathcal D_\infty$
and on $D(H)$ by (1) of domains and graph approximation.
Together with the constant $S$ relation and momentum
(4) this determines all brackets. Translations commute
with every charge on both invariant domains. All
graded Jacobi identities hold there by ordinary
associativity and cancellation of paired signs,
including the identities with local polynomial
operators. For Lie algebra Lorentz derivatives on
the local span use the smooth test transformations
of locality (2) and the finite matrices in domains
(5). Derivatives preserve that span by the compact
support of each transformed test near identity.

At the finite regulator the singlet projections
annihilate infinitesimal gauge transformations:
vary every occurrence of an endpoint, including
transports and the Majorana slots. The two transformations
at a joined endpoint cancel, and at an invariant tensor
the sum vanishes by its Lie kernel, including $d^{abc}$
as well as $f^{abc}$. A trace kills the remaining
commutator. These statements also hold for the actual
finite transformations by equivariance. The exact
blocking, scalar extraction and invariant Taylor
coordinates preserve this identity. In measured
arrays the contracted frame and opposite endpoint
indices transform together. Thus on the physical
singlet algebra gauge action is identity at every
stage. Its infinitesimal action is zero on the
cyclic core with invariant vacuum, hence on its
closure as a zero operator.

Here the defining triplet can detect triality,
and the external background tests of data §3 have
their own sector weights. No averaging over them,
or over chiral images of $y_*$, enters (1).
The original $\mathbb Z_6$ law takes the scalar in
the first action to the character of two undotted
rows and likewise in the dotted action. On a selected
phase this relates transformed phases and need not
be an internal invariance. A nonzero constant in
either scalar still integrates to zero against the
exact spatial derivative. Thus the vanishing follows
from the projected surface and infrared bounds on
this vacuum core with the boundary property of sector
(2). It gives no vanishing theorem for an imposed
wall or string background.
