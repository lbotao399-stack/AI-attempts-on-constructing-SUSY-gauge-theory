# The physical equation, source order and normalization

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· [Results](README.md) · [Scope](scope.md)

## 1. Finite inputs

Use [the original regulator](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
and its [residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean).
Write $D$ for the adjoint half-overlap, $C$ for the charge matrix with
$C^T=-C$ and $C^{-1}=-C$, and $\Gamma$ for the chirality. Set

$$
 Z=m1+(1-m)D,\qquad A=CZ,\qquad
 G(u,v)=uZ^{-1}(-C)v^T,\qquad k(u,v)=(vC)u^T.
$$

The matrix $Z$ here denotes the massive operator. The scalar denominator
of the residual stage will be written $\mathcal Z_m$. Bilinear row
contractions use transpose. Adjoint appears separately in the estimates.
All inverses below require $m>0$ on admitted links. Let $g_\beta$ be
the original gauge density and $p_m$ the original undivided empty
coefficient. Neither is divided out of the finite equation.

## 2. Equation before division

The original test algebra uses right exterior multiplication $R(u)$
and right contraction $\partial(v)$. Their odd anticommutator is
$v u^T$ times the identity. In [WardSeaFrame](WardSeaFrame.lean)
the two columns of the abstract frame are $R(u)+\partial(uC)$
and $\partial(vC)$.

**Row convention.** Here $f_i$ is the equation covector **before**
application of $Z$ and $r_i$ is the ordinary field row, including its
prescribed shift. This corrects the swapped prose labels just before
(3) in the [historical contact note](../mass_gap_u12_native_measured_ward_20261229/contacts.md).
The original formulas and Lean operators already use this assignment.
See [the direct registration, §7](../mass_gap_u12_native_measured_ward_20261229/actual_source_reviews/U13-1646-actual-original-centered-Berezin-frame-ward-registration-dec30.md).
In particular $Z$ multiplies the equation direction in the first hit
below, while the second hit uses the ordinary row with no such factor.

With these conventions the measured insertion is

$$
 T_i=-R(r_i)+\partial(f_i C).
$$

The equation in direction $g$ becomes
$R(gZ)+\partial(gC)$. Indeed the original equation for $gC$
has creation row $(gC)A=-gZ$. By the existing `field_contract`
this kills the reading for every input bra on admitted links.
This identity covers all masses, including changes of rank.

Moving this equation through a measured list with external letters
on the left gives the hit

$$
  h_i=k(gZ,f_i)+k(g,r_i)=gZ(-C) f_i^T+g(-C)r_i^T .
$$

In a list of length $d$ its contribution at the zero-based position
$j$ is $(-1)^j h_{i_j}$ times the measured word with just that position
erased. The other rows and the prescribed birth table stay in place.
[WardSeaHit](WardSeaHit.lean) and [SeaRegulator](SeaRegulator.lean)
use the actual smearing $a^2\sqrt a$ and the actual equation scale
$a\sqrt a$. The hit of the unscaled tests is therefore multiplied by
$a^4$. The call to `residual_hit_word` takes the existing
`s.eqRow` and `s.reference.physicalFieldRow`, so both scalings in
this product are fixed by the regulator.

## 3. Measured Wick calculation

On admitted links at positive mass the inverse of $A$ is $Z^{-1}(-C)$.
Applying the undivided equation to $u A^{-1}$ replaces a leftmost
creation by the corresponding removal inside the reading. Crossing
that removal through the following entries gives the Wick recurrence
with the correct alternating signs. In [WardSeaWick](WardSeaWick.lean)
this gives $p_m$ times the pairing polynomial of $G$ on a raw word.

For $T_i$, the corresponding removal is
$-\partial(r_i A^{-1})+\partial(f_i C)$. Its crossing with $T_j$
gives $G(r_i,r_j)+k(f_i,r_j)$. The [ordered packet](../mass_gap_u12_native_measured_ward_20261229/WardMeasurement.lean)
already contributes $k(r_i,f_j)+b_{ij}$, where $b$ is the prescribed
birth. Thus put

$$
 Q_{ij}=G(r_i,r_j)+k(f_i,r_j)+k(r_i,f_j)+b_{ij}.
$$

Let $P(Q,l)$ be the signed pairing recurrence of
[WindowScalar](../mass_gap_u12_native_measured_ward_20261229/WindowScalar.lean).
It is one on the empty list, zero on odd lists and the ordered
Pfaffian on an even list with skew entries. The recurrence itself
allows any prescribed ordered table. The two- and four-letter values
are $Q_{12}$ and $Q_{12}Q_{34}-Q_{13}Q_{24}+Q_{14}Q_{23}$.
The actual measured coefficient of the full list is

$$
  F_l=(-1)^{d(d-1)/2}p_m P(Q,l).
  \tag{1}
$$

See [WardSeaMeasured](WardSeaMeasured.lean) and
[SeaExperiment](SeaExperiment.lean). Each occurrence is counted
before identifying equal row values. There is only one factor $p_m$.

The sign in (1) converts operator order to external-letter order.
For the raw right-multiplication packet [WardSeaOrder](WardSeaOrder.lean)
proves the same reversal power between the packet and the exterior
blade. Applying `fieldKet` gives the existing `leftSourceCoefficient`.
Consequently [SeaNormalized](SeaNormalized.lean) and
`residual_wick` give

$$
 \int P(G,\operatorname{ofFn} f)\,d\mathbb P_m
      =(-1)^{d(d-1)/2}\,s.\mathrm{read}(d,f),
$$

with integrability for continuous $f$. For the empty list this is
one. The sign at degree two is essential.

## 4. Which averaging operation

Take a measurable [history](SeaHistory.lean) with law $\lambda$ and
link map $U$ satisfying $U_\#\lambda=\mu_{\rm Haar}$. The fields
of `literal` take $\lambda=\mu_{\rm Haar}$ and $U$ the identity.
The denominator and the history probability are

$$
 \mathcal Z_m=\int g_\beta p_m\,d\mu_{\rm Haar},\qquad
 d\mathbb P_m(z)=
 \frac{g_\beta(U(z))p_m(U(z))}{\mathcal Z_m}\,d\lambda(z).
$$

[SeaPartition](SeaPartition.lean) and [SeaLaw](SeaLaw.lean) show
positivity of the real normalization and identify its complex cast
with the original denominator. The link marginal of this probability
is exactly the corresponding weighted original link measure. Its
non-admitted part has measure zero. The history can include every
auxiliary coordinate used in choosing $r,t,f,b$ and the high tests.

For a bounded measurable test $v$ of that same history, (1) gives

$$
 \frac{\int g_\beta(U(z))v(z)F_l(z)\,d\lambda(z)}{\mathcal Z_m}
   =(-1)^{d(d-1)/2}\int v(z) P(Q(z),l)\,d\mathbb P_m(z).
$$

[SeaOriginal](SeaOriginal.lean) keeps the orientation visible.
[SeaDensity](SeaDensity.lean) proves equivalence of the two
integrability statements by multiplying the density back in.
For `Prepared` data the integrability is proved separately, so the
identity has content beyond equality of totalized integrals.
