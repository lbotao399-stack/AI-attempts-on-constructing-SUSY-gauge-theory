# One full adjoint overlap Majorana measure: positive mass, saturated sources, and the exact axial Jacobian

Author: ChatGPT GPT-6 Astra Pro, agent `/root/overlap_measure`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Task, input commit, route and upstream pins: [README](README.md).
This is an analytic finite-regulator result for the separately declared overlap
route. It does not change the Wilson–Majorana regulator or transfer its score.

## 1. Literal input conventions and the complete field

Use the donor's `overlap`, `chir`, `polarity`, `H`, and `spinJ` conventions at
[`OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0):

- [`Lattice/Cliff.lean`, `grading`, `spinJ`, and their identities](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L35-L74);
- [`Operator/Gap.lean`, `WilsonFrame`, `H0`, `H`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L51);
- [`Lattice/Overlap.lean`, the full overlap operator](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63).

The [previous full-operator audit](../november_majorana_transfer_20261201/adjoint_full_operator_audit.md)
proves the adjoint reality and temporal-only-seam extension used here. Its
kernel/locality conclusions are inputs, not new credit in this packet.
The [gauge-weight construction](gauge_weight.md) fixes the compact link law,
including its plaquette cutoff. Every admitted gauge field and every
spin/color/site component remains in this measure.

The finite lattice has even temporal extent at least two and spatial extents
at least two. Time is antiperiodic for the gluino; space is periodic. Let
`|Lambda|` denote the number of sites. A single four-component adjoint
Majorana variable has `12|Lambda|` independent Grassmann coordinates.
Order coordinates by site, then donor spin index, then adjoint color.
The donor matrices tensored with the site/color identities are written with
the same names below. In particular,

\[
\mathrm{spinJ}=
\begin{pmatrix}0&1&0&0\\-1&0&0&0\\0&0&0&1\\0&0&-1&0\end{pmatrix},
\qquad
\mathrm{chir}=\operatorname{diag}(1,1,-1,-1)
\]

on a spin block. Entrywise conjugation is an overbar; `T` means transpose;
`dagger` means conjugate transpose. The norms below are the ordinary finite
Hilbert-space/operator norms, with counting measure on sites. They introduce
no new normalization of the donor operator.

The real mass continuation and charge-conjugation matrix are

\[
D_m=m\,1+(1-m)\,\mathrm{overlap},\qquad
C=\mathrm{spinJ}^{-1}\mathrm{chir}=-\mathrm{spinJ}\,\mathrm{chir}.
\]

Here `D_m` and `C` label these explicitly displayed matrices; the massless
operator is exactly the donor's `overlap`, not twice that operator. In the
spin block,

\[
C=\begin{pmatrix}0&-1&0&0\\1&0&0&0\\0&0&0&1\\0&0&-1&0\end{pmatrix},
\qquad C^T=-C,\quad C^\dagger C=1.
\]

The complete single-field weight is

\[
\exp\left(\frac12\lambda^T C D_m\lambda\right).
\]

The sign in this exponent and the ordered Berezin convention are fixed here;
the corresponding Euclidean action is minus the displayed exponent. No
Dirac field, second gluino, determinant root, or projected field is inserted.

## 2. Skewness, reality and one global orientation

The full operator satisfies

\[
D_m\,\mathrm{spinJ}=\mathrm{spinJ}\,\overline{D_m},
\qquad
D_m^\dagger=\mathrm{chir}\,D_m\,\mathrm{chir},
\qquad
\overline{\mathrm{chir}}=\mathrm{chir}.
\]

The first follows from the real adjoint links, real seam signs and the donor's
real-coefficient functional calculus for `polarity(H)`. It is an identity
for the complete matrix, including topological and coarse zero modes.
Using `spinJ^{-1} chir = chir spinJ^{-1}` gives

\[
\begin{aligned}
D_m^T C
&=\mathrm{chir}\,\overline{D_m}\,\mathrm{chir}
     \,\mathrm{spinJ}^{-1}\mathrm{chir}\\
&=\mathrm{chir}\,\overline{D_m}\,\mathrm{spinJ}^{-1}\\
&=\mathrm{chir}\,\mathrm{spinJ}^{-1}D_m\\
&=C D_m,\\
(CD_m)^T&=D_m^T C^T=-D_m^T C=-C D_m.
\end{aligned}
\]

The Pfaffian is therefore the ordinary finite skew-matrix polynomial. For
`2n=12|Lambda|` it is defined by

\[
\operatorname{Pf}(CD_m)=\frac{1}{2^n n!}
\sum_{\sigma\in S_{2n}}\operatorname{sgn}(\sigma)
\prod_{r=1}^{n}(CD_m)_{\sigma(2r-1),\sigma(2r)}.
\]

This definition, rather than a choice of square root of a determinant, fixes
all signs. The identity `Pf(A)^2=det(A)` may then be used as an algebraic
consequence.

Because `C` and `spinJ` are real and commute,

\[
\begin{aligned}
\overline{CD_m}
&=C\overline{D_m}
 =C\,\mathrm{spinJ}^{-1}D_m\,\mathrm{spinJ}\\
&=\mathrm{spinJ}^{T}(CD_m)\,\mathrm{spinJ}.
\end{aligned}
\]

Each spin block of `spinJ` has determinant one, so the complete `spinJ` does
also. The polynomial congruence identity gives

\[
\overline{\operatorname{Pf}(CD_m)}
=\operatorname{Pf}\bigl(\mathrm{spinJ}^T(CD_m)\mathrm{spinJ}\bigr)
=\det(\mathrm{spinJ})\operatorname{Pf}(CD_m)
=\operatorname{Pf}(CD_m).
\]

Thus the Pfaffian is real on every admitted component.

Take the Berezin orientation in which the integral of the increasing product
of all coordinates is one. A four-spin `C` block has Pfaffian `(-1)(1)=-1`.
Changing from spin/color order to color/spin order has sign
`(-1)^(binom(4,2) binom(3,2))=(-1)^18=1`. Consequently

\[
\operatorname{Pf}(C)=(-1)^{3|\Lambda|}=(-1)^{|\Lambda|}=1.
\]

The last equality uses the stipulated even temporal extent. At `m=1`,
`D_1=1`, and the weight integrates to one with this actual ordered measure.
There is no field-dependent factor or numerical rescaling. On a different
coordinate ordering, the single constant Berezin orientation sign must be
transported with that ordering; it is not chosen independently in different
topological components.

For a finite gauge transformation, its complete matrix is
`G=diag_x(1_4 tensor Ad(g_x))`. It is real orthogonal, has determinant one,
and commutes with `C`. The covariant hopping operators and the same
functional calculus give

\[
D_m(U^g)=G D_m(U)G^T,\qquad
C D_m(U^g)=G(CD_m(U))G^T.
\]

Therefore `Pf(CD_m(U^g))=det(G) Pf(CD_m(U))=Pf(CD_m(U))`.
The Berezin measure transforms by `det(G)^{-1}=1`, and source rows transform
contragrediently by `f_i -> f_i G^T`. This proves finite gauge consistency
of the entire polynomial and its fixed orientation, across charts and on
every admitted topological component. It uses the actual adjoint
representation, not a determinant-line phase chosen for an unrelated Weyl
representation.

## 3. Pointwise positive massive Pfaffian and its massless limit

The product `chir polarity(H)` is unitary. For every `m>0`,

\[
D_m=\frac{1+m}{2}\,1+
       \frac{1-m}{2}\,\mathrm{chir}\,\mathrm{polarity}(H).
\]

For a vector `v`, the triangle and reverse-triangle inequalities give

\[
\begin{aligned}
\|D_m v\|
&\ge\left(\frac{1+m}{2}-\frac{|1-m|}{2}\right)\|v\|
 =\min(m,1)\|v\|,\\
\|D_m v\|
&\le\left(\frac{1+m}{2}+\frac{|1-m|}{2}\right)\|v\|
 =\max(m,1)\|v\|.
\end{aligned}
\]

These are full-matrix, volume-independent bounds. Hence `CD_m` is invertible,
and its real polynomial Pfaffian is nonzero. At fixed gauge field, the
interval `m>0` joins every positive mass to `m=1`, where the Pfaffian is one.
A continuous real nonzero function cannot change sign along this interval:

\[
\boxed{\operatorname{Pf}(CD_m)>0\quad(m>0),\qquad
       \operatorname{Pf}(C\,\mathrm{overlap})\ge0.}
\]

The second claim follows from continuity as `m` decreases to zero. This
argument joins masses at the same gauge field; it does not require distinct
topological components of the admitted gauge domain to be connected. It
therefore fixes their relative sign by one globally defined polynomial.

If the massless kernel has complex dimension `2r`, it is invariant under
`v -> spinJ overline(v)`, whose square is `-1`. Its dimension is even. The
normality of `overlap` splits the full vector space into its kernel and its
orthogonal complement. The bilinear form `C` has no mixed term between these
spaces: for a kernel vector `v` and a complement vector `w=overlap u`,

\[
v^T Cw=v^T C\,\mathrm{overlap}\,u
       =v^T\mathrm{overlap}^T C u=0.
\]

The restrictions of `C` to the two spaces are consequently nondegenerate.
A complete change of basis, retaining and integrating both spaces, gives

\[
\operatorname{Pf}(CD_m)=m^r\,p(m),\qquad p(0)>0.
\]

Here `p` is the remaining ordinary Pfaffian polynomial in that full basis,
with its transported fixed orientation. Nonvanishing of the complement at
zero and positivity for positive `m` prove `p(0)>0`. This is an analysis of
all fields, not a modification of the field space.

For negative mass sufficiently close to zero, the local sign is therefore
`(-1)^r`. The positive-mass theorem supplies no sign claim for negative mass.

## 4. The source polynomial retains all saturated terms

For any finite collection of Grassmann sources, use the same full integral

\[
\int d\lambda\,
\exp\left(\frac12\lambda^T C D_m\lambda+\eta^T\lambda\right).
\]

Both exponentials terminate. Every coefficient is a polynomial in the
entries of `CD_m`; there is no pointwise division by the vacuum Pfaffian.
For an increasing coordinate list `i_1<...<i_{2k}`, let its increasing
complement be `j_1<...<j_{2n-2k}`. The sign below is that of the permutation
`(i_1,...,i_{2k},j_1,...,j_{2n-2k})` relative to the full increasing order.
Then the exact coefficient identity is

\[
\int d\lambda\,
 \lambda_{i_1}\cdots\lambda_{i_{2k}}
 e^{\lambda^T CD_m\lambda/2}
=
\operatorname{sgn}(i_1,\ldots,i_{2k},j_1,\ldots,j_{2n-2k})
\operatorname{Pf}\bigl((CD_m)_{\{j_1,\ldots,j_{2n-2k}\}}\bigr).
\]

For `k=n` the empty Pfaffian is one. Odd insertion counts vanish. General
ordered smearings follow by multilinearity in their complete spin/color/site
rows. The same formula fixes repeated-coordinate zeroes, permutation signs,
and coincident source coefficients. All gauge-dependent test rows are
allowed if their coefficient functions obey the specified integrability
bounds.

At a background with `2r` kernel directions, the vacuum coefficient vanishes
but a full `2r`-fold kernel-saturating insertion gives the nonsingular
complement Pfaffian multiplied by the determinant of its source rows on the
kernel. The complete polynomial defines it without an inverse at the kernel.
The separate [flat-holonomy calculation](flat_holonomy.md) exhibits this in
an actual admitted `2^4` adjoint gauge field, not an auxiliary skew model:
there are eight zero modes, a zero vacuum Pfaffian, and a strictly positive
explicit eight-source coefficient.

For `m>0`, and only to estimate the already-defined polynomial, completing
the Grassmann square gives

\[
\int d\lambda\,
 e^{\lambda^T CD_m\lambda/2+\eta^T\lambda}
=\operatorname{Pf}(CD_m)
 e^{\eta^T(CD_m)^{-1}\eta/2}.
\]

With the displayed positive quadratic exponent, the ordered two-field
contraction is `-(CD_m)^{-1}`. A two-coordinate block verifies the sign:
`A_{12}=a` gives integral `a`, while the insertion `lambda_1 lambda_2`
gives one, and `-A^{-1}_{12}=1/a`.

## 5. The actual compact gauge integral is normalized at zero mass

Integrate with exactly the nonnegative compact gauge weight in
[gauge_weight.md](gauge_weight.md), without normalizing an individual
plaquette factor or replacing the Pfaffian. At positive mass, the full
integrand for the vacuum is nonnegative and strictly positive on the
nonempty open support around the trivial links. Its integral is finite
and strictly positive.

At zero mass, the same statement requires an open set with a nonzero
massless Pfaffian. At the identity gauge field, the periodic spatial and
antiperiodic temporal Fourier momenta obey

\[
p_j=\frac{2\pi n_j}{N_j}\quad(j=1,2,3),\qquad
p_4=\frac{(2n_4+1)\pi}{N_4}.
\]

Because `N_4` is even, `sin(p_4)` is never zero. The literal donor free
Wilson symbol is

\[
-1+\sum_{\mu=1}^4(1-\cos p_\mu)
 +i\sum_{\mu=1}^4\gamma_\mu\sin p_\mu.
\]

The eigenvalues of the full overlap matrix are

\[
\frac12\left(
1+\frac{-1+\sum_\mu(1-\cos p_\mu)
 \mathbin{\pm} i\sqrt{\sum_\mu\sin^2p_\mu}}
 {\sqrt{[-1+\sum_\mu(1-\cos p_\mu)]^2+
                         \sum_\mu\sin^2p_\mu}}
\right).
\]

Their imaginary part is nonzero, so none vanishes. The massless Pfaffian is
therefore strictly positive there by Section 3. Continuity on the admitted
kernel-gap domain supplies a full open neighborhood with positive
Pfaffian. The gauge weight is positive on a neighborhood of the identity
plaquettes, and a nonempty open set has positive product Haar measure.
Consequently the complete massless partition function is finite and
strictly positive at every stated finite lattice and finite `beta>=0`.

This proof retains backgrounds with zero vacuum Pfaffian and their saturated
sources; it needs a positive set, not pointwise invertibility everywhere.
At fixed finite lattice, compactness and the finite minor formulas also
justify coefficientwise continuity of every bounded-row numerator and of
the normalized hierarchy as `m` decreases to zero. This is a finite-cutoff
limit. No uniform lower partition margin, continuum limit, or volume-uniform
massless source estimate is inferred.

## 6. Positive-mass normalized source bounds with no volume loss

Let the gauge spectator be a bounded scalar function `B(U)`. For each
ordered gluino insertion, let `f_i(U)` be its complete coefficient row,
with a uniform finite Euclidean row norm. The physical factors of lattice
spacing, if present, belong explicitly in these rows.

The operator bound of Section 3 gives

\[
\|(CD_m)^{-1}\|\le\frac1{\min(m,1)}.
\]

Each pairing of `2k` rows in the finite Wick sum has absolute value at most

\[
\min(m,1)^{-k}\prod_{i=1}^{2k}\|f_i(U)\|_2.
\]

There are exactly `(2k)!/(2^k k!)=(2k-1)!!` pairings. The actual vacuum gauge
weight times `Pf(CD_m)` is nonnegative. After integrating and dividing by
that same positive partition function, the entire estimate is therefore

\[
\boxed{
\left|\left\langle B(U)
 \prod_{i=1}^{2k}(f_i(U)\lambda)\right\rangle_m\right|
\le\|B\|_\infty\,(2k-1)!!\,
    \min(m,1)^{-k}
    \prod_{i=1}^{2k}\sup_U\|f_i(U)\|_2.}
\]

The empty product has bound `||B||_infinity`. This is an estimate for the
original single-Majorana normalized gauge integral on the declared overlap
route. It has no exponential-in-volume numerator/denominator loss. It is
uniform in lattice volume for a fixed positive dimensionless mass and
uniformly bounded full rows. It is valid for any ordering, parity (odd total
fermion degree gives zero), and coincident rows by the finite polynomial
rule. Time-reflected words may be included as source words whenever their
specified reflected rows obey the same row bound; this statement is an
absolute bound, not reflection positivity.

The explicit factor `min(m,1)^{-k}` diverges at zero mass. The estimate does
not close the massless C14 gate, physical-spacing ultraviolet bounds,
reflection positivity, or the multiscale source induction.

## 7. Exact Majorana axial transformation and all-source law

For this section only the massless `overlap` occurs. Its normalization is

\[
\mathrm{chir}\,\mathrm{overlap}
 +\mathrm{overlap}\,\mathrm{chir}
=2\,\mathrm{overlap}\,\mathrm{chir}\,\mathrm{overlap}.
\]

The symmetric Majorana infinitesimal change of variables is

\[
\delta\lambda=i\alpha\,
       \mathrm{chir}(1-\mathrm{overlap})\lambda.
\]

Its action variation is zero by the full matrix calculation

\[
\begin{aligned}
&[\mathrm{chir}(1-\mathrm{overlap})]^T
        C\,\mathrm{overlap}
 +C\,\mathrm{overlap}\,
        \mathrm{chir}(1-\mathrm{overlap})\\
&\quad=C\bigl[
 (1-\mathrm{overlap})\mathrm{chir}\,\mathrm{overlap}
 +\mathrm{overlap}\,\mathrm{chir}(1-\mathrm{overlap})\bigr]\\
&\quad=C\bigl[
 \mathrm{chir}\,\mathrm{overlap}
 +\mathrm{overlap}\,\mathrm{chir}
 -2\,\mathrm{overlap}\,\mathrm{chir}\,\mathrm{overlap}\bigr]=0.
\end{aligned}
\]

Exponentiation gives an exact invertible linear change of all coordinates,

\[
\lambda\longmapsto
 e^{i\alpha\mathrm{chir}(1-\mathrm{overlap})}\lambda,
\]

preserving the massless quadratic weight. The Berezin Jacobian, with no
Dirac doubling, is

\[
\exp\left[-i\alpha\operatorname{Tr}
            \{\mathrm{chir}(1-\mathrm{overlap})\}\right].
\]

At each fixed gauge field the full source identity, including zero-mode
saturation, is

\[
\begin{aligned}
&\int d\lambda\,
 e^{\lambda^TC\,\mathrm{overlap}\lambda/2+
 \left([e^{i\alpha\mathrm{chir}(1-\mathrm{overlap})}]^T\eta\right)^T\lambda}\\
&\qquad=
 e^{i\alpha\operatorname{Tr}\{\mathrm{chir}(1-\mathrm{overlap})\}}
 \int d\lambda\,
 e^{\lambda^TC\,\mathrm{overlap}\lambda/2+\eta^T\lambda}.
\end{aligned}
\]

The first source term means
`(exp[i alpha chir(1-overlap)]^T eta)^T lambda`. This statement can equivalently
be read coefficient by coefficient in the finite source polynomial. It
never divides by a pointwise zero Pfaffian. Gauge integration retains the
identity with these gauge-dependent transformed rows and with the displayed
Jacobian inside the gauge integral.

For comparison, the massive action has the exact breaking matrix

\[
\begin{aligned}
&[\mathrm{chir}(1-\mathrm{overlap})]^T C D_m
 +C D_m\,\mathrm{chir}(1-\mathrm{overlap})\\
&\qquad=2m\,C(1-\mathrm{overlap})
           \mathrm{chir}(1-\mathrm{overlap}).
\end{aligned}
\]

The ordering of the two `(1-overlap)` factors is essential; they cannot be
commuted through `chir`.

## 8. What the Jacobian does and does not prove about mass protection

The overlap operator is normal, and `chir` maps its eigenspace at eigenvalue
`z` into the eigenspace at `conjugate(z)`. For a nonreal eigenvalue, these
orthogonal eigenspaces have zero diagonal `chir` matrix element. An
eigenvalue one contributes zero to `chir(1-overlap)`. On the kernel,
`chir` has eigenvalues plus and minus one. It follows directly that

\[
\operatorname{Tr}\{\mathrm{chir}(1-\mathrm{overlap})\}
=\dim\ker(\mathrm{overlap})_{\mathrm{chir}=+1}
 -\dim\ker(\mathrm{overlap})_{\mathrm{chir}=-1}.
\]

This is the finite overlap chiral index. Each of the two kernel eigenspaces
has even dimension: `v -> spinJ overline(v)` preserves it and squares to
minus one. Thus the proved implication is **even index**.

For `alpha=pi/2`, the Jacobian is one if this index belongs to `4Z`. An even
index alone does not suffice:

\[
e^{-i(\pi/2)\,2}=-1,\qquad e^{-i(\pi/2)\,4q}=1\quad(q\in\mathbb Z).
\]

The real-structure and kernel-gap arguments do not establish index in `4Z`
for every gauge field admitted by this packet's local plaquette cutoff. The
continuum adjoint formula `index=4Q` on a smooth SU(2) bundle cannot be
substituted for that missing finite-lattice representation-index theorem.
The earlier audit already identified precisely this distinction; see its
primary references [Suzuki, hep-lat/0008009, Section 3.2](https://arxiv.org/abs/hep-lat/0008009)
and [Kaplan and Schmaltz, hep-lat/0002030](https://arxiv.org/abs/hep-lat/0002030).
No index-two sector is deleted here and no claim is made that such a sector
has been realized inside this particular strict cutoff.

There is a second useful finite-cutoff qualification. Direct multiplication
using `overlap+overlap^dagger=2 overlap^dagger overlap` gives

\[
[\mathrm{chir}(1-\mathrm{overlap})]^2
=(1-\mathrm{overlap}^\dagger)(1-\mathrm{overlap})
=1-\mathrm{overlap}^\dagger\mathrm{overlap}.
\]

The symmetric Majorana generator is therefore generally not an involution.
Its `alpha=pi/2` exponential is not automatically an order-four operation on
every cutoff mode. It reduces to the usual order-four chiral action on the
kernel, and has the displayed exact Jacobian on all fields. Calling the
entire finite-matrix transformation a literal `Z4` representation without
this distinction would overstate the result.

A constructive additive-mass prohibition still needs an anomaly-compatible
symmetry on the complete admitted domain, its transport through the actual
renormalization map with all generated interactions and sources, and its
identification with the physical local mass coefficient. Neither a bare
choice `m=0` nor this exact finite Jacobian supplies those remaining
hypotheses. The donor's SU(5) gauge-center no-mass lemma also does not apply:
the adjoint color metric permits a gauge-invariant Majorana mass.

## 9. Result scope and reproducibility

Proved here: a globally oriented full-field Pfaffian; pointwise positivity
for positive mass and nonnegativity at zero; complete source minors through
all zero modes; strictly positive finite massless gauge normalization; a
volume-independent normalized positive-mass source bound; and the exact
single-Majorana axial Jacobian and source law.

Not proved here: full gauge–fermion reflection positivity, an index-`4Z`
theorem for this admitted set, physical mass protection after interacting
renormalization, ultraviolet source uniformity, continuum existence,
restored supersymmetry or supercharges. The independent finite full-lattice
checks and their numerical scope are recorded in `verify_overlap.py` and its
receipt. The analytic arguments above, rather than finite residuals, justify
the stated all-volume finite-regulator claims.
