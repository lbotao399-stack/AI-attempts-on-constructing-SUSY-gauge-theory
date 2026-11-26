# An exact covariant-difference identity for the complete cubic defect

27 November 2026, Asia/Shanghai. Human operator: Li Botao
(lbotao399-stack). Author: ChatGPT, GPT-6 Astra Pro, coordinating /root.
Issue149 / cliff40-15, original Wilson--Majorana B08, continuing PR166.
Scientific input: e73b5f462ca661f3fee0d7b365915e79d7c921d9.
Main inspected: d752d60d42443378ada25f04e6d5d80e5b13b9bc.
Bounded output: n1/research/cliff40_20261126/15/b08_local/cubic/.

**Result.** At every original compact link configuration the full
point-split cubic defect has an exact expression with one covariant
finite difference on a fermion leg. Its coincident cubic cancels only
after the complete four-direction Clifford sum. In the unexpanded
difference rows its coefficient price is exactly \(336/\beta\) per
output spinor and \(1344/\beta\) for all four outputs. No physical
spectral-gap, exponential-clustering or infinite-volume input enters.

The coincident cancellation and its leading smooth-field consequence
are prior E07 results, credited to Claude Code and its separately
attributed review in the newly merged
[E07 inventory](sources/e07_inventory.md). The new statement here is
the complete finite-lattice, arbitrary-link transported-difference
identity and its exact source price. It is useful only when the actual
covariant differences can be estimated. It does not prove the full
interacting determinant comparison or B08. Accepted Wilson score: 40.

## 1. Original source, normalization and full endpoint derivatives

Keep the original four-component gluino, all three adjoint colors,
both endpoints of every hopping link, the original charge matrix
\(C\), and all four \(\gamma_\mu\). The original generators \(T_a\)
act on adjoint color by the commutator \(\operatorname{ad}(T_a)\).
This is the original color action, not a change of field variables.
The source from the
[original complete Ward identity](sources/current_and_ward.md) is

\[
B_{\rm cubic}(U;x)
=\frac1\beta\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[
\lambda^TC\left(
X_{(x,\mu),a}D_W
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W
\right)\lambda
\right],
\qquad \beta=4/g^2.
\tag{1}
\]

The mass term of \(D_W\) has zero link derivative. This source
identity therefore does not require a fermion inverse or a mass gap.
The physical applications retain the original signed mass cap.

For the outgoing link, the two nonzero differentiated hopping blocks,
with their original orientation, are

\[
\begin{aligned}
(XD_W)_{x,x+\mu}
&=-\frac12(1-\gamma_\mu)
  \operatorname{ad}(T_a)\operatorname{Ad}U_{x,\mu},\\
(XD_W)_{x+\mu,x}
&=+\frac12(1+\gamma_\mu)
  \operatorname{Ad}U_{x,\mu}^{-1}\operatorname{ad}(T_a).
\end{aligned}
\tag{2}
\]

The incoming derivative combination in (1) is the right derivative
of the incoming link. This follows from the original adjoint action:
the displayed row of its inverse converts the left generator into
the right generator. Its two blocks are

\[
\begin{aligned}
\left[(\operatorname{Ad}U^{-1})^{ab}X_bD_W\right]_{x-\mu,x}
&=-\frac12(1-\gamma_\mu)
  \operatorname{Ad}U_{x-\mu,\mu}\operatorname{ad}(T_a),\\
\left[(\operatorname{Ad}U^{-1})^{ab}X_bD_W\right]_{x,x-\mu}
&=+\frac12(1+\gamma_\mu)
  \operatorname{ad}(T_a)\operatorname{Ad}U_{x-\mu,\mu}^{-1}.
\end{aligned}
\tag{3}
\]

Every temporal sign in (2)--(3) is that of the original antiperiodic
shift. The neighbor field in these formulas includes that sign
when an endpoint crosses the seam.

Because the full Majorana matrix \(C XD_W\) is skew, reversing the
two Grassmann fields in the other endpoint block gives the same
bilinear contribution. Thus (2)--(3), including both factors of two,
give

\[
\begin{aligned}
&\lambda^TC\left(
X_{(x,\mu),a}D_W
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\\
&\quad=
\lambda_x^TC\,\operatorname{ad}(T_a)
\left[
(1+\gamma_\mu)\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}
-(1-\gamma_\mu)\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}
\right].
\end{aligned}
\tag{4}
\]

Equation (4) is an exact equality of the complete Grassmann
polynomials. It is not an equation of motion inside an expectation.

## 2. Complete coincident cancellation and the finite-difference formula

The original four-dimensional Clifford/Fierz identity gives

\[
\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda_x^TC\,\operatorname{ad}(T_a)\gamma_\mu\lambda_x\right]
=0.
\tag{5}
\]

All twelve Majorana coordinates at \(x\) occur in (5). The
[merged E07 inventory](sources/e07_inventory.md), equations in its
cubic row and replay section, supplies precisely this coincident
cancellation in the original normalization. The new verifier also
checks every coefficient of the complete cubic polynomial using
the pinned original Clifford and color matrices. This is a complete
finite-dimensional algebra identity. It is not a sample of gauge
fields or a statement about the physical measure.

The cancellation is not directional. In the pinned frame the
individual \(\mu=0,1,2,3\) polynomials have respectively
\(9,10,10,9\) nonzero monomials per output spinor. Only their full
sum vanishes. Removing any direction before invoking (5) is invalid.

Subtract the vanishing expression (5), with its exact coefficient
\(2/\beta\), from (1) evaluated through (4). The result is

\[
\boxed{\begin{aligned}
B_{\rm cubic}(U;x)
={}&\frac1\beta\sum_{\mu,a}\gamma_\mu\lambda_x^a\,
\lambda_x^TC\,\operatorname{ad}(T_a)\\
&\quad\cdot\Big[
(1+\gamma_\mu)
 \big(\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}-\lambda_x\big)\\
&\hspace{20mm}-
(1-\gamma_\mu)
 \big(\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}-\lambda_x\big)
\Big].
\end{aligned}}
\tag{6}
\]

Every summand now contains a complete covariant finite difference.
No coincident term or contact has been discarded: the term added
during the expansion is exactly the full zero polynomial (5).
There is no interpolation between gauge laws, division by a
Pfaffian, or integration in this argument. Consequently (6) holds
at every original compact link configuration.

For clarity, retain both first- and second-difference parts. The
bracket in (6) equals exactly
\[
-\left(\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}
-\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}\right)
-2\gamma_\mu\left[
\lambda_x-\frac12\left(
\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}
+\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}\right)\right].
\tag{7}
\]
In particular the full lattice expression is
\[
\boxed{\begin{aligned}
B_{\rm cubic}(U;x)
=-\frac2\beta\sum_{\mu,a}\gamma_\mu\lambda_x^a\,
\lambda_x^TC\,\operatorname{ad}(T_a)
\Bigg\{
\frac12\left(
\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}
-\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}\right)
+\gamma_\mu\left[
\lambda_x-\frac12\left(
\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}
+\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}
\right)\right]\Bigg\}.
\end{aligned}}
\tag{8}
\]
No term of (8) is replaced by a leading continuum term.

## 3. Exact coefficient price before expanding the difference rows

Use the same absolute source-coefficient convention as the preceding
[complete cubic source estimate](sources/spacetime_two_jet_sources.md).
In (6) keep each twelve-coordinate covariant difference as the
displayed linear row. This is an exact linear source row on the
original fields; the Gaussian or physical measure still integrates
all original variables. The two values in that row must not be
estimated separately before using a difference-kernel bound.

Each original gamma row has one entry of modulus one. The entry
sum of \(C(1\pm\gamma_0)\) is \(4\), and that of
\(C(1\pm\gamma_\mu)\) is \(8\) for each spatial direction.
Every \(\operatorname{ad}(T_a)\) has two entries of modulus one.
There are two endpoint-difference rows per direction and three colors.
Hence the full price per output spinor is

\[
3\cdot2\cdot2\cdot4
+3\cdot3\cdot2\cdot2\cdot8
=48+288=336.
\tag{9}
\]

Canonical exterior reordering in the complete difference-row
polynomial gives exactly \(273\) nonzero monomials in each output,
and the sum of their coefficient moduli is exactly \(336\).
Consequently

\[
\boxed{\text{all-four-output difference-row price}=1344/\beta.}
\tag{10}
\]

This statement measures the coefficients before expanding the
displayed covariant difference rows into two values. It does not
assign those rows unit physical norm or assume a derivative estimate.
At arbitrary links the adjoint transports remain part of each row.
Their covariances and responses must be controlled under the actual
law.

At identity links the same formula gives the complete original
source, now with an ordinary finite difference on one of its three
fermions. Each nonzero monomial has all three distinct colors.
The complete identity-reference covariance remains color diagonal,
including under scalar local mass variations. All internal cubic
contractions therefore vanish in that reference. This is the prior
color fact, applied to the exact row identity (6); it is not extended
to arbitrary-link contractions.

In the full cubic square, each source contributes one difference.
The color-allowed crossing matching either places both differences
on one covariance line or places them on two different lines. Both
cases must be included. The accompanying connected-source proof
estimates those complete finite-difference kernels and every local
mass insertion. Ordinary odd-source parity alone would not give
this three-crossing-line property.

## 4. Scope under blocking and parameter responses

An exact linear identity of source polynomials commutes with
complete fine-field integration and with every exact blocking
operation retaining the full sources. Thus (6) can be carried
through the original Wilson--Majorana step without changing its
coarse gauge measure, fermion action, scalar normalization or
generated higher-degree source terms. A single coarse coefficient
cannot replace the complete resulting source.

The right side of (6) need not be small at a rough interacting
configuration. A covariant-difference identity by itself supplies
no uniform interacting decay, no small determinant defect, and
no trajectory or endpoint theorem.

For link derivatives, every derivative of an adjoint transport
in (6) must also be kept; it can produce an undifferenced neighboring
field. Thus the displayed difference alone is not a bound for
arbitrary gauge responses. At fixed source fields and links, the
only explicit coupling dependence here is \(1/\beta\), while its
explicit mass derivative is zero. Differentiating physical
expectations also differentiates the complete law and its sources.
Those additional terms are not zero.

The proof is entirely local algebra on the original nine-site
source support. It contains no physical Hamiltonian spectral
statement and no large-distance clustering hypothesis. The
companion reference difference estimates use the explicitly known
finite-volume antiperiodic free covariance, not a nonperturbative
Yang--Mills mass gap.

## Verification

The read-only verifier checks the full Clifford/color algebra,
the complete coincident polynomial, every formal matrix coefficient
of all eight endpoint transports, the original differentiated
hopping formula with both orientations, the difference decomposition,
the exact source price, noncommuting compact adjoint-link fixtures,
the full 108-coordinate ambient source algebra, and the temporal seam
signs. In the noncommuting fixture, 96 coordinates have nonzero source
coefficients; the other twelve are the exact zeros of the original
temporal Wilson hopping blocks and remain integrated variables.
Its negative controls retain nonzero individual directions,
the second-difference term, and the arbitrary-link color caveat.

The complete coefficient checks prove the finite polynomial identity
they enumerate. They do not prove a uniform interacting source bound.
No Lean declaration or proof-assistant certification is claimed.
