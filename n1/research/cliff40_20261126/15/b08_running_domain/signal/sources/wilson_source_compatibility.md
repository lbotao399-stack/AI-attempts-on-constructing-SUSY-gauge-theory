# One complete Wilson functional across transfer, blocking and local subtractions

**24 November 2026. Reviewed structural B10 theorem.**

See the separate [independent compatibility review](../compact/wilson_compatibility_independent_review.md). The scope remains the exact regulated source-functional identity stated below; the critical trajectory and normalized induction are not included.

This theorem identifies the complete regulated source functional. It does not
assert a critical trajectory, a closed quantitative blocking induction, or a
continuum limit. Its parameterwise equality keeps those questions separate
from a possible mismatch of regulators or source normalizations.

## 1. Statement and the source class

Fix the complete compact SU(2) Wilson gauge theory with one adjoint Majorana
field, the oriented measure `d_C lambda`, periodic gauge and spatial
boundaries, and antiperiodic fermion time. Keep every original link and every
original Majorana coordinate. Take `g>0` and `|m|<=1/2592`; the exact transfer
construction gives a strictly positive physical thermal partition throughout
this interval, even where individual background Pfaffians have either sign.

The source class in this theorem consists of **all finite ordered Grassmann
polynomials in the original field**, with bounded measurable functions of the
complete compact original gauge field as coefficients. Arbitrary finite odd
source tags, gauge spectators, and all their subset coefficients are allowed.
A bound need only be finite at each fixed cutoff for this structural identity.
The physical reflection/transfer estimate applies on its separately specified
gauge-invariant, positive-time, continuous slice-coefficient subalgebra.

At each fixed cutoff this class includes the current, contact and local
high-energy subtractions already declared in E03/E05. Their actual estimates
retain their own `m>=0` hypothesis. Calling a coefficient renormalized does
not change its definition or extend that hypothesis.

**Theorem.** For every member of this source class and every finite blocking
depth, the following representations have exactly the same normalized
original coefficient:

- the canonical Wilson–Majorana compact Berezin integral;
- the hopping-variable integral, with its exact Jacobian and source scaling;
- on its stated physical source algebra, the single-Majorana thermal transfer
  trace with the exact coincident source map;
- the complete density obtained from the original ordered-edge Haar
  disintegration and normalized Majorana kernels;
- the complete density obtained from the new normalized averaged compact
  gauge kernels and the same Majorana kernels, with its actual reference
  gauge marginal;
- any of these representations with the existing E03/E05 subtraction and
  its full residual transported as the same original functions.

The identity includes every source-saturated kernel coefficient and every
contact. It uses the original physical partition function. No equality of a
positive lifted normalizer with that physical partition is presumed.

## 2. Canonical variables, hopping variables, and the physical trace

The hopping parameter and canonical field conversion are exactly

\[
 \kappa=\frac1{2(m+4)},\qquad
 \lambda=\sqrt{2\kappa}\,\chi_{\rm hopping},\qquad
 D_{\rm hopping}=2\kappa D_W(m).
 \tag{1}
\]

There are `12V` original Majorana coordinates. The Berezin Jacobian is
therefore `(2 kappa)^{6V}`. For an arbitrary hopping-variable polynomial,
the exact unnormalized equality is

\[
 \begin{split}
 &\int dU\,d_C\chi_{\rm hopping}
 e^{-S_W/g^2-\chi_{\rm hopping}^TC D_{\rm hopping}\chi_{\rm hopping}/2}
                  \mathcal O(U,\chi_{\rm hopping})\\
 &\quad=(2\kappa)^{6V}
 \int dU\,d_C\lambda
 e^{-S_W/g^2-\lambda^TC D_W\lambda/2}
                  \mathcal O(U,(2\kappa)^{-1/2}\lambda).
 \end{split}
 \tag{2}
\]

In particular `Z_hopping=(2 kappa)^{6V} Z_m`. A hopping source row is multiplied
by `(2 kappa)^{-1/2}` in canonical variables. Conversely an original canonical
source row is multiplied by `sqrt(2 kappa)` when inserted into the hopping
transfer construction. These constants cancel between numerator and
denominator only after the same source conversion has been made.

The exact one-Majorana transfer map used here is the pinned theorem
[`source_transfer_theorem.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md).
Its positive local Fock density is `F_kappa(U)`. For every complete
same-slice coherent polynomial its inserted operator is

\[
 \widehat{\mathcal O}_\kappa
  =F_\kappa^{-1/2}F_\kappa[\mathcal O]F_\kappa^{-1/2}.
 \tag{3}
\]

The bracket in (3) is the **full** coherent Berezin integral of that
polynomial. For a monomial ordered with all `psi` factors before all
`bar psi` factors, it is exactly

\[
 F_\kappa[\psi_{i_1}\cdots\psi_{i_r}
                  \bar\psi_{j_1}\cdots\bar\psi_{j_s}]
 =(2\kappa)^{-(r+s)/2}
 c_{i_1}\cdots c_{i_r}F_\kappa
                  c_{j_1}^\dagger\cdots c_{j_s}^\dagger.
 \tag{4}
\]

Each canonical field from (1) cancels one factor `(2 kappa)^{-1/2}` in
(4). All Grassmann reordering signs are kept before applying this formula.
The coherent two-spinor representation is an invertible rewriting of all
four original Majorana components.

The map (3) is not multiplicative. In the pinned one-mode calculation, with
positive hopping entry `b`,

\[
 \widehat{\bar\psi\psi}_\kappa
        -\widehat{\bar\psi}_\kappa\widehat\psi_\kappa
       =-b^{-1}\mathbf1.
 \tag{5}
\]

For the corresponding canonical fields the same contact is
`-2 kappa b^{-1} 1`. This finite identity is not a claim that the full gauge
system factorizes into modes; it records the normalization of the coincident
map. The general coincident polynomial is always handled by (3).

The temporal gauge change retains one compact holonomy at every spatial
site. Integrating those holonomies gives the trace on the same invariant
physical Hilbert space in numerator and denominator. The exact relation is

\[
 \operatorname{Tr}_{\rm physical}\mathcal T^{N_t}
       =Z_{\rm hopping}=(2\kappa)^{6V}Z_m.
 \tag{6}
\]

The ordinary trace is antiperiodic in fermion time. A parity-weighted trace
has periodic fermion time and is a different functional. It is not substituted
for (6). Every ordered physical source word, with coincident factors grouped
inside (3), has the same normalized coefficient as (2).

## 3. Exact kernel insertion and the source dictionary

The old ordered-product construction disintegrates the original product
Haar measure with Jacobian one. Its complete source identity is
[`exact_blocking.md`](../../stage30_20261124/wilson/exact_blocking.md).
All coarse SU(2) configurations are retained and every physical factor stays
inside the fine fiber integral.

For the new averaged gauge block, the kernel and its denominator are those
in [`averaged_compact_block.md`](../gauge/averaged_compact_block.md). At each
fine field its integral over all new coarse gauge links is exactly one.
It is positive and gauge covariant; it need not push original Haar to product
coarse Haar. The actual reference marginal `pi_j`, backward conditional law,
and complete density operation are proved in
[`exact_reference_transport.md`](../kernel_normalization/exact_reference_transport.md).
The initial density relative to that note's normalized reference Gaussian is
exactly

\[
 2^{6V}\exp\left[-\frac{S_W}{g^2}
     -\frac12\lambda^TC(D_W-2)\lambda\right].
 \tag{7}
\]

Multiplying by the reference Gaussian cancels both the `2^{6V}` and the
added quadratic form. Thus (7) is the same original measure, not a Gaussian
replacement of it.

For either gauge prescription the normalized Majorana kernel has physical
mean `Q lambda/sqrt(3)` and covariance `C^{-1}/3`. Multiplying the original
integrand by all kernels and then integrating **all** auxiliary variables
returns the original polynomial before any original gauge or fermion
integration. Finite Grassmann algebra and compact Haar Fubini therefore give

\[
 \boxed{
 \int \pi_j(U_j)dU_j\,d\gamma_0(\chi_j)
             \rho_j[\mathcal O](U_j,\chi_j)
       =\int dU\,d_C\lambda\,
          e^{-S_W/g^2-\lambda^TC D_W\lambda/2}\mathcal O(U,\lambda).}
 \tag{8}
\]

Here `rho_j[O]` is the complete transported **decorated density**: apply the
exact density operation to the product of the initial density and `O`.
This definition does not divide by a coarse density. Equation (8) therefore
continues to hold when a source-free coarse coefficient vanishes.
Taking `O=1` proves that the empty coefficient on the left is exactly `Z_m`.
Division by this same positive global number identifies the normalized
functionals in the theorem.

The theorem also identifies every arbitrary retained source polynomial:
integrate that polynomial against the complete forward auxiliary kernels to
obtain its pullback polynomial in the original fields. At each fixed cutoff
its gauge coefficients are bounded on the compact original domain, since the
kernel denominators are continuous and strictly positive. Insert that exact
pullback into the right side of (8). No claim that an arbitrary retained
polynomial belongs to the physical positive-time algebra is made.

At a fixed complete gauge history, the repeated fermion mean and covariance
are exactly

\[
 b^{-1/2}Q_j\lambda,\qquad
 \frac{1-b^{-1}}2 C^{-1},\qquad b=3^j.
 \tag{9}
\]

All intermediate gauge variables remain in their normalized integrals.
For a physical retained field at side `R=ab`, its complete linear-source
pullback is

\[
 \boxed{
 e^{-\frac{1-b^{-1}}{4R^3}\eta^TC^{-1}\eta}
                  e^{\eta^T R^{-3/2}b^{-1/2}Q_j\lambda}.}
 \tag{10}
\]

The first factor is an auxiliary contact. For tags inserted at several retained
depths, all cross-depth contacts are also fixed. If `s <= t`, let
`Q_(t<-s)` denote the product of the actual coisometries from depth `s` to
`t`, with the identity at equal depths. At a fixed gauge history the
conditional centered covariance is exactly

\[
 \operatorname{Cov}(\chi_s,\chi_t)
 =\frac{1-3^{-s}}2\,3^{-(t-s)/2}
           C_s^{-1}Q_{t\leftarrow s}^{T}.
\]

The opposite block is its negative transpose. To verify this, write the
later field as `3^{-(t-s)/2} Q_(t<-s) chi_s` plus the later independent
Gaussian increments, each with covariance `C^{-1}/3`. All increments have
been integrated; their independence here is the exact factorization of the
auxiliary Gaussian kernels, not independence of physical coarse fields.
This gives the entire joint source contact matrix, including physical
factors `R_s^{-3/2} R_t^{-3/2}` when those fields are physically scaled.
Multiplying the corresponding complete contact factor by its terminating
inverse gives the physical mean-source functional. One may not count this
factor as a physical gluino correlation. The distinction is decisive in
[`averaged_kernel_source_corollary.md`](averaged_kernel_source_corollary.md):
for the nonnegative bare-mass physical sequence the nonempty mean-source
coefficients vanish, while the auxiliary factor remains nontrivial.

## 4. The lifted normalizer and the full physical normalizer are different

At the first step fix a retained gauge configuration. Let `nu` be its exact
backward reference gauge probability: the old Haar fiber for the ordered
block, or the actual law (3) in `exact_reference_transport.md` for the averaged
block. Let `pi_1` denote its reference marginal, with `pi_1=1` in the old
ordered-product case.

The complete fine and retained matrices are

\[
 L=D_W+Q^\dagger Q,\qquad D'=3-3QL^{-1}Q^\dagger.
 \tag{11}
\]

Their full positive fine-Pfaffian normalization and its associated conditional
probability are

\[
 \begin{split}
 Z_{\rm lift}(U_1)
 &=\int d\nu(U\mid U_1)e^{-S_W/g^2}
                       \frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)},\\
 d\mu_{\rm lift}(U\mid U_1)
 &=Z_{\rm lift}(U_1)^{-1}d\nu(U\mid U_1)e^{-S_W/g^2}
                       \frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}.
 \end{split}
 \tag{12}
\]

Positivity in (12) follows from the complete fine gap on the signed interval,
not from positivity of the original background Pfaffian at negative mass.
All coarse-field components remain present. Completing the full fine Gaussian
with the original left source tags gives the decorated coarse density,
relative to `pi_1 dU_1 d_C chi`, exactly as

\[
 \begin{split}
 &3^{-6V_c} Z_{\rm lift}(U_1)
 \mathbb E_{\rm lift}\left[
 \exp\left\{-\tfrac12\chi^TC D'\chi
 +\sqrt3\eta^TF L^{-1}Q^\dagger\chi
 -\tfrac12\eta^TF L^{-1}C^{-1}F^T\eta\right\}\right].
 \end{split}
 \tag{13}
\]

In particular the source-free physical marginal, relative to `pi_1 dU_1`, is

\[
 \boxed{
 3^{-6V_c}Z_{\rm lift}(U_1)
    \mathbb E_{\rm lift}\left[
                  \frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(C)}
                            \right].}
 \tag{14}
\]

Therefore the exact physical normalization is

\[
 \boxed{
 Z_m=3^{-6V_c}\int \pi_1(U_1)dU_1\,
 Z_{\rm lift}(U_1)
 \mathbb E_{\rm lift}\left[
                  \frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(C)}
                            \right].}
 \tag{15}
\]

Equations (13)–(15) are the missing dictionary whenever a scale estimate is
stated under the positive lifted law. The expectation of the full retained
Pfaffian is part of the physical marginal. It can never be replaced by one.
No bound on its inverse, on `Z_lift/Z_m`, or on a normalized conditional ratio
at every coarse field follows from these identities. At zero retained scalar
density use (13), without division, to transport all saturated source terms.
Later non-Gaussian steps use the complete decorated-density identity (8),
not a guessed repetition of a Gaussian formula.

## 5. Ward words and reflected words are transported as whole polynomials

The original gauge, axial, and supersymmetry Ward equations are finite
integration-by-parts identities for the original compact Berezin integral.
Apply (8) separately to every complete insertion in any such identity,
including its explicit breaking and contact terms. Their normalized sum is
unchanged. This is a single-functional assertion, not an assertion that the
Wilson action has exact conserved supersymmetry.

For the axial law, the original breaking insertion is exactly

\[
 \tfrac12\lambda^TC\{\gamma_5,D_W(m)\}\lambda.
 \tag{16}
\]

All block coisometries commute with `gamma_5` and preserve `C`. Direct
Gaussian differentiation therefore gives the same complete blocked density
operator as the earlier C06 theorem, with contact coefficient
`(1-b^{-1})/2`. The gauge kernels are independent of the Majorana variables,
so their insertion leaves that identity unchanged. Source variations and
all higher fermion terms remain in the full decorated density.

When a gauge variation or a parameter derivative acts on a partial block,
it also acts on the normalized gauge kernel and its denominator. Both terms
are kept. After complete auxiliary integration their sum is zero because it
is the derivative of the pointwise normalization one. This reasoning does
not discard kernel derivatives inside an uncompleted partial integral.

For the physical reflection statement, form the original polynomial
`Theta(O) O` with the established spinor reflection, order reversal, and all
odd signs **before** applying (8). Its integral is exactly the original
nonnegative reflected form on the physical source algebra. The transformation
(3) respects this original involution with its coincident contacts. Neither
(3) nor the conditional density operation is multiplicative. Consequently
replacing the transported reflected polynomial by a naive product of two
separately transported insertions would be a different expression.

No identification with a naive reflection of the new averaged auxiliary
links or their path choices is required or claimed. The positive form being
identified is the actual original physical one.

## 6. The existing local subtractions retain the same coefficients

The E03 vacuum diagonal subtraction is the original Wilson expectation

\[
 -a^{-4}\left\langle\sum_{a,\mu<\nu}
                (F_{\mu\nu}^a(0))^2\right\rangle_m
       \int\overline f h\,\mathbf1_4.
 \tag{17}
\]

Both the expectation in its coefficient and the contact to which it is
applied use the same `Z_m`. Apply (8) to the full clover-square insertion to
compute that coefficient in any blocked representation. The resulting number
is exactly (17); it is not the corresponding expectation in a lifted or
independently chosen coarse measure. The full pseudoscalar spin matrix is
retained before the actual reflection average used in the E03 proof.

For E05, the bounded original high covariance is exactly

\[
 C_b=b^{-1}m_\chi(H/b)\gamma_5,\qquad H=\gamma_5D_W.
 \tag{18}
\]

Here `b` has the high-energy-threshold meaning fixed in the E05 note, not
the blocking length in (9). Its source factor is
`exp[-eta^T C_b C^{-1} eta/2]`. The residual source polynomial is defined by
multiplying the complete original polynomial by the terminating inverse
factor, so the product is an identity on every compact field, including
kernels. The actual degree-five local Taylor subtraction, its ordinary
coefficient-density version, and its complete residual are the original
functions defined in
[`local_high_energy_subtraction.md`](../../stage35_20261124/currents/local_high_energy_subtraction.md).

Transport those original factors together inside the same decorated density.
Because they depend on the original gauge field, they are not replaced by
similar-looking functions of an averaged gauge link, pulled outside a gauge
integral, or recomputed under `mu_lift`. Linearity of (8) gives exactly the
same subtracted normalized coefficient. The E05 proof's positive-mass
estimate retains its stated parameter domain; the structural identity does
not extend that estimate to negative mass.

The physical action in this theorem remains `S_W/g^2 + lambda^TC D_W(m)lambda/2`.
The only currently specified action parameters are the same `g` and `m` in
all representations. The E03/E05 subtractions are observable subtractions,
not a new action. An exact addition and subtraction of a local term during
an algebraic density reorganization preserves (8) only when both terms and
the complete remainder are retained. A future change of the actual action
requires its own common-measure and positivity check.

## 7. Gauge sectors, zero crossings and the final scope

No kernel changes the original group, admits only a subset of coarse links,
or removes rough fields. The original thermal gauge holonomies remain
integrated. A source may include the indicator of any measurable sector
specified in the original model; pointwise kernel normalization proves (8)
with that indicator still present. This statement does not invent an integer
topological classification on arbitrary rough Wilson fields. Any declared
background or sector weight stays in the original integrand throughout.

The original Berezin orientation is fixed once. Equations (2), (8), and
(13) are identities of complete finite polynomials, with only the established
gapped fine inverse in (13). No square root of a determinant or inverse of a
massless physical matrix chooses a sign or defines a saturation coefficient.
They therefore preserve every zero crossing and source-saturated sector.

The theorem supplies one complete source functional and one exact dictionary
for every currently used representation and local subtraction. No native or
four-corner regulator comparison is imported. Its identities hold at every
finite cutoff and are therefore preserved along any subsequently established
common parameter sequence, without an accumulated algebraic error.

They do **not** prove that such a critical sequence exists, that a normalized
source ratio is uniformly bounded there, or that the new reference marginal
has the old cell-factorizing connected polymer estimate. The latter marginal
has its own exact probability normalization and global full-density
contraction, as proved in `exact_reference_transport.md`; its local connected
induction still needs a separate theorem. B09, C15, C18 and the remaining
critical-source obligations retain those limits.

**Review request:** compare the structural theorem above with all three
unchanged B10 acceptance clauses. Do not count a change of wording in the
old Wilson gap as evidence, and do not count this theorem as any of the
unproved critical or continuum statements just listed.
