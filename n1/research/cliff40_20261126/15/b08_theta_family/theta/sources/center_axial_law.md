# Wilson–Majorana: exact center background and axial breaking laws

Status: candidate completion of A09 on the Wilson–Majorana route,
subject to independent review. The law is established before division
by a partition function and retains the full finite source polynomial.

Use the regulator, field normalization, antiperiodic Majorana time
condition, and mass interval in `thermal_mass_endpoint.md`. The
derivation itself is algebraic at every finite volume and every real
mass. The physical positive thermal theory has trivial external center
background. Other backgrounds below are external probes; their positive
normalization is not asserted.

The standard Wilson approach keeps its chiral regulator breaking
explicit; see
[Curci and Veneziano, *Supersymmetry and the lattice: a reconciliation?*](https://doi.org/10.1016/0550-3213(87)90660-2).
The background interpretation of a one-form center symmetry is described
in
[Gaiotto, Kapustin, Seiberg and Willett, *Generalized global symmetries*](https://arxiv.org/abs/1412.5148).
All finite-cutoff identities used here are derived below.

## 1. External center background

Assign a sign `b_p` to every oriented elementary plaquette, with the same
sign for opposite orientations. Require the product of the six face
signs of every elementary cube to be one. This is the closed `Z_2`
two-cochain condition. It includes nontrivial flux through the periodic
two-cycles; no globally defined plaquette potential is assumed.

The background-coupled gauge action is

\[
 S_g(U;b)=\beta\sum_p
       \left(1-\frac{b_p}{2}\operatorname{tr}_{\mathbf2}U_p\right).
                                                               \tag{1}
\]

Let `z_e` be arbitrary signs on links, the same on a link and its
opposite orientation. Define their plaquette coboundary by the product
over the four boundary links. The finite one-form background gauge
transformation is

\[
 U_e\longmapsto z_eU_e,\qquad
 b_p\longmapsto b_p\prod_{e\in\partial p}z_e.                \tag{2}
\]

Each plaquette product picks up precisely the displayed boundary sign.
Since its square is one, (1) is unchanged. A cube contains every boundary
edge twice, so the transformed background remains closed. Successive
transformations compose by multiplying the link signs, and a sign of
the form `z_{xy}=s_x s_y` has trivial plaquette coboundary. This gives
the ordinary redundancy of background gauge transformations.

The adjoint representation satisfies `Ad(z_e U_e)=Ad(U_e)` exactly.
Thus every adjoint shift, `D_W(m)`, its Majorana form, and its complete
source coefficients are unchanged by (2). This also holds on the
temporal seam: a center sign has trivial adjoint action and does not
alter the antiperiodic spin sign. Normalized Haar measure is invariant
under the link translations in (2).

Denote by `I_b[O]` the full unnormalized gauge and Majorana integral of
a bounded gauge/Grassmann source polynomial `O`. The exact identity is

\[
 \boxed{\displaystyle
 I_b[O(U,\lambda)]
   =I_{b\,\delta z}[O(zU,\lambda)].}                       \tag{3}
\]

Here `delta z` means exactly the boundary product in (2). Equation (3)
holds coefficient by coefficient, also at zero background Pfaffians.
It does not need a normalized measure in the transformed background.
Center-neutral adjoint source families have identical functionals on
the two sides.

Ordinary vertex `SU(2)` gauge transformations conjugate plaquette
holonomies and act by real determinant-one adjoint changes on every
Majorana spinor. They preserve (1), the fermion action and its Berezin
orientation. They commute with (2), since the signs are central. This
proves consistency with the original gauge redundancy.

For example, a fundamental Wilson loop changes by the product of the
link signs on the loop. If it bounds a plaquette surface, multiplying
the loop by the product of `b_p` on that surface makes it invariant
under (2): the two boundary sign products cancel. Changing the surface
by a closed two-cycle multiplies it by exactly the background flux
through that cycle. This is the declared background dependence of a
center-charged observable, not an ambiguity suppressed by a gauge
choice.

## 2. Axial change of variables and its complete breaking term

Separate the Wilson operator in the existing spinor space as

\[
 \begin{aligned}
 D_W(m)&=m+R+K,\\
 R&=\frac12\sum_{\mu=0}^3(2-T_\mu-T_\mu^\dagger),\\
 K&=\frac12\sum_{\mu=0}^3\gamma_\mu(T_\mu-T_\mu^\dagger).
                                                               \tag{4}
 \end{aligned}
\]

`R` is the Wilson term. It commutes with chirality, while `K`
anticommutes with chirality. The charge identity is
`gamma_5^T C=C gamma_5`.

For a constant real angle `alpha`, make the **full** finite-dimensional
change

\[
 \lambda\longmapsto e^{i\alpha\gamma_5}\lambda .             \tag{5}
\]

The trace of `gamma_5` is zero on every four-spinor fiber, hence the
Berezin Jacobian is exactly
`exp[-i alpha Tr gamma_5]=1`. This is the raw Wilson measure, not an
index-modified chiral measure. The transformed quadratic form is

\[
 S_f(e^{i\alpha\gamma_5}\lambda)-S_f(\lambda)
 =\frac12\lambda^T C(m+R)(e^{2i\alpha\gamma_5}-1)\lambda
 =:\Delta S_\alpha.                                        \tag{6}
\]

The kinetic term is unchanged because `K` anticommutes with
chirality. Equation (6) retains the entire Wilson term and the mass.
The exact finite identity is

\[
 \boxed{\displaystyle
 I_b[O(\lambda)]
   =I_b[e^{-\Delta S_\alpha}
                 O(e^{i\alpha\gamma_5}\lambda)].}           \tag{7}
\]

The exponential in (7) is its full finite Grassmann polynomial.
Differentiating gives the unnormalized Ward identity

\[
 \boxed{\displaystyle
 I_b[\delta_5 O]
   =i\,I_b[O\,\lambda^T C\gamma_5(m+R)\lambda],
 \qquad\delta_5\lambda=i\gamma_5\lambda.}                   \tag{8}
\]

The axial variation is an even derivation, with its ordinary product
rule on an ordered Grassmann word. Its action on every source factor is
retained in `delta_5 O`. There is no division by a Pfaffian in this
derivation, so it applies on every exact kernel stratum.

For a local periodic real multiplier `alpha(x)`, the same Jacobian is
one site by site. The action variation, before collecting lattice
current terms, is explicitly

\[
 \delta S_f
 =\frac i2\lambda^T C
   \left([K,\alpha]+\{R,\alpha\}+2m\alpha\right)\gamma_5\lambda .
                                                               \tag{9}
\]

The commutator with the nearest-neighbor `K` is the exact finite
difference of the local axial parameter. The anticommutator with `R`
is its explicit Wilson insertion. Equation (9), inserted on the right
of the change-of-variables identity, is the complete local regulated
axial Ward law, including all source contacts. The multiplier is
periodic so that (5) preserves the antiperiodic Majorana time condition.

## 3. Joint center and axial response

The operators in (4) are unchanged by every center transformation (2).
Hence the explicit breaking polynomial in (6) and (9) is the same in
the transformed links. The two changes of variables commute, giving

\[
 I_b[O(U,\lambda)]
 =I_{b\,\delta z}
  [e^{-\Delta S_\alpha}\,
             O(zU,e^{i\alpha\gamma_5}\lambda)] .             \tag{10}
\]

There is no additional finite-cutoff axial Jacobian phase in this
Wilson identity. In particular `alpha=pi/2` is **not** an exact axial
symmetry at zero bare mass: it changes the Wilson term in (6).
`alpha=pi` gives ordinary fermion parity. A quantized mixed center–axial
anomaly or an index-based zero-mode selection rule cannot be imported
from the native regulator into (10).

The target continuum anomaly, the removal or renormalization of the
Wilson breaking insertion, and tuning the interacting soft mass remain
in the later chirality and quantum Ward milestones. This note supplies
the exact finite laws that those estimates must start from.

## 4. Completion scope

All compact gauge links, the complete adjoint four-component Majorana
field, every source degree, and every kernel-saturated coefficient are
retained. The external background is defined on the actual lattice,
its one-form gauge consistency is proved, and its combination with the
explicitly broken axial law is exact. These are precisely the
chirality-breaking alternative in A09. No exact native index law,
critical-mass trajectory or continuum anomaly restoration is claimed.

The shared `verify_axial_mass.py` checks the global and local axial
matrix identities, their Jacobians, and the source-bearing change of
variables for the complete 24-dimensional test matrices. Its center
test uses all 192 Majorana coordinates on a `2^4` lattice, all 96
plaquettes, and a closed background with nontrivial torus flux. It
checks closure before and after an arbitrary link-sign change and
verifies that the complete Wilson matrix is unchanged. The numerical
certificate is `axial_mass_verification.json`; the proofs of the
identities for all finite lattices are the algebra above.
