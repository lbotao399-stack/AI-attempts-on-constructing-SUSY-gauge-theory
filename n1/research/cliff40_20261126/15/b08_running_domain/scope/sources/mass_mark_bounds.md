# Exact bounds for every complete uniform mass mark

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent /root.
Task stage41-ward-20261124, Issue104. Scientific input:
510b290145227725715cff8cd36b0842652beb48.
Separate mathematical review is required before integration.

## 1. Original fields, sources and mass

Keep exactly the original Wilson theory and notation of
[the normalization theorem](../../stage45_curved_20261124/mass/wilson_mass_normalization.md).
There are \(12V\) Majorana generators, \(2k\) original source rows
\(F_1,\ldots,F_{2k}\), the complete unnormalized coefficient \(P_{m,F}(U)\),
the unitary charge form \(C\), and the original Wilson matrix \(D_W(m)\).
The rows and a bounded gauge spectator \(O(U)\) may depend on all compact
spacetime links; they are independent of the bare mass unless stated
otherwise. No time-slice factorization is assumed.

The matrix mass dependence and known norm bound are
\[
 D_W(m+z)=D_W(m)+z\,1,\qquad
 \|C\|=1,\qquad
 \|D_W(m)\|\le m+8,\qquad m>-1.
 \tag{1}
\]
Here \(z\) is a complex displacement of the same uniform bare mass.
The integer \(r\ge0\) below counts full uniform mass derivatives. Each
derivative inserts the complete sum of local scalar mass terms, with
all coincident marks included.

For every \(0\le r\le6V-k\),
\[
 \boxed{
 |\partial_m^r P_{m,F}(U)|
 \le
 \frac{(6V-k)!}{(6V-k-r)!}\,
 (m+8)^{6V-k-r}
 \prod_{j=1}^{2k}\|F_j(U)\|_2 .}
 \tag{2}
\]
For \(r>6V-k\) the derivative is exactly zero. Odd source coefficients
are identically zero. At full source saturation \(k=6V\), the original
unnormalized coefficient is mass-independent; its normalized expectation
still depends on the physical denominator.

## 2. Complete polynomial calculation

Dependent source rows give a zero exterior insertion. Otherwise make the
same invertible unitary change of all \(12V\) integration coordinates
used in the normalization theorem. The inserted rows contribute
\(\det(FF^\dagger)^{1/2}\); every remaining integration is the exact
complementary Pfaffian. Its size is \(2(6V-k)\). Its skew matrix is
affine in \(z\), with constant-part norm at most \(m+8\) and
mass-direction norm at most one. This is an identity for the original
complete insertion integral.

At the fixed real center \(m\), apply a unitary congruence to this
entire complementary skew matrix. The complex skew-matrix normal-form
theorem gives \(6V-k\) paired blocks, whose nonnegative entries are its
paired singular values, including zero pairs. This classical matrix
input is [Youla, Corollary 2, p.701](https://doi.org/10.4153/CJM-1961-059-8).
Every singular value is at most \(m+8\); the transformed mass-direction
matrix still has norm at most one. The congruence contributes only a
unit-modulus determinant to the Pfaffian.

Use the exact Pfaffian expansion of the sum of these two full skew
matrices. To contribute to the coefficient of \(z^r\), a term must
select \(r\) complete paired blocks from the constant normal form.
There are exactly
\[
 \binom{6V-k}{r}
 \tag{3}
\]
such selections. For each selection the complementary constant
Pfaffian is the product of the other \(6V-k-r\) singular values.
The selected mass-direction Pfaffian has modulus at most one,
because every singular value of that full principal minor is at
most its operator norm, which is at most one. Signs remain in the
exact expansion before absolute values are taken.

In the next display, \([z^r]\) means the coefficient of \(z^r\) in
the complete original polynomial. Thus
\[
 \begin{aligned}
 |[z^r]P_{m+z,F}(U)|
 &\le
 \binom{6V-k}{r}(m+8)^{6V-k-r}
 \det(FF^\dagger)^{1/2}\\
 &\le
 \binom{6V-k}{r}(m+8)^{6V-k-r}
 \prod_{j=1}^{2k}\|F_j(U)\|_2 .
 \end{aligned}
 \tag{4}
\]
Multiplying by \(r!\) proves (2). The degree is exactly bounded by
\(6V-k\), which proves the assertion for larger \(r\). Zero singular
values require no limiting inverse and no separate prescription.
The normal form is used to bound a finite algebraic identity; all
physical fields and all source coefficients remain in the original
functional.

The factor in (2) cannot be decreased in a norm-only theorem:
when the constant skew matrix and its mass direction are the same
unitary skew form, with the constant multiplied by a positive scalar,
its full Pfaffian is that scalar to the power \(6V-k\).
Every derivative in (2) then saturates the bound.

## 3. The original signed physical expectation

Integrating (2) retains the same \(Z_{\rm gauge}\). The physical
partition satisfies
\[
 Z_m\ge(1+m)^{6V}Z_{\rm gauge},\qquad
 0\le\frac{\partial_m Z_m}{Z_m}\le\frac{6V}{1+m}.
 \tag{5}
\]
The normalized first derivative therefore obeys
\[
 \boxed{\begin{aligned}
 \left|\partial_m
  \left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|
 \le{}&
 \frac{(m+8)^{6V-k}}{(1+m)^{6V}}
 \left(\frac{6V-k}{m+8}+\frac{6V}{1+m}\right)\\
 &\times\sup_U\left[
 |O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right].
 \end{aligned}}
 \tag{6}
\]
This holds throughout the entire real interval \(m>-1\), without a
complex-mass Cauchy circle. It replaces the earlier
\(2\,9^{6V-k}\) unnormalized derivative bound by the exact polynomial
factor \((6V-k)(m+8)^{6V-k-1}\). The factor containing
\(6V/(1+m)\) in (6) remains, even for a saturated source.

For the complete Ward residual, its two unmarked physical amplitudes
vanish exactly. Holding its scalar mixing coefficients fixed at the
mass being differentiated, the normalization derivative cancels.
With every original term and its coefficient budget retained, the
right side of equation (5) of the
[residual note](../../stage45_curved_20261124/mass/ward_residual_and_conditioning.md)
can therefore be replaced by
\[
 \boxed{
 \frac{1}{(1+m)^{6V}}
 \sum_{\text{all original residual terms}}
 (6V-k)(m+8)^{6V-k-1}
 \bigl(\text{term's complete coefficient budget}\bigr).}
 \tag{7}
\]
The term has original degree \(2k\). This is a bound on the complete
signed sum of mass marks, with its exact vacuum cancellation. It is
not a bound on the sum of their absolute values. It does not remove
coupling factors already present in those physical coefficients.

## 4. Every normalized derivative, with the denominator retained

For completeness, the full scalar-mass source theorem already proves
\[
 \frac{|\partial_m^jZ_m|}{j!Z_m}
 \le \binom{6V}{j}(1+m)^{-j},\qquad 0\le j\le6V,
 \tag{8}
\]
and derivatives of \(Z_m\) vanish beyond its degree. This is the
uniform-source specialization of equations (13)--(16) in
[local_mass_sources.md](../../intrinsic_covariance_20261125/local_mass_sources.md).
It is an inherited normalized theorem, not a new claim here.

Expand the reciprocal physical partition as a power series around
the same real mass. Its constant coefficient is one. For a coefficient
of order \(r-s\), expand the geometric series of
\(Z_{m+z}/Z_m-1\), retaining every ordered composition
\(j_1+\cdots+j_\ell=r-s\) with positive parts. The integer \(\ell\)
counts those parts, and \(s\) is the derivative order assigned to the
unnormalized inserted coefficient. Equations (4) and (8) give the
explicit all-order result
\[
 \boxed{\begin{aligned}
 &\left|\partial_m^r
 \left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|\\
 &\le
 \frac{r!(m+8)^{6V-k}}{(1+m)^{6V}}
 \sup_U\left[|O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right]\\
 &\quad\times
 \sum_{s=0}^{\min(r,\,6V-k)}
 \binom{6V-k}{s}(m+8)^{-s}
 \sum_{\ell=0}^{r-s}
 \ \sum_{\substack{j_1+\cdots+j_\ell=r-s\\1\le j_i\le6V}}
 \prod_{i=1}^{\ell}\binom{6V}{j_i}(1+m)^{-j_i}.
 \end{aligned}}
 \tag{9}
\]
The empty product and the empty composition contribute one exactly
when \(r-s=0\), and contribute zero otherwise. Thus (9) gives (6)
at \(r=1\), and keeps all denominator derivatives at saturation.
The reciprocal expansion is valid in the nonzero complex neighborhood
already proved by the cited local-mass theorem. Equation (9) is a
finite coefficient calculation for every specified \(r\), not an
assertion that the reciprocal partition is a polynomial.

## 5. Complete exterior-norm interface

Use the global exterior coefficient sum at the canonical radius \(h=2\).
It sums the absolute coefficient of every source monomial times
\(2^{\text{degree}}\), with the actual compact gauge supremum.
Additional weights at least one in this global sum can only increase
the upper bound. The full degree-zero coefficient is included. This
is not the supremum over a single support root. Converting a rooted
interaction norm to this global sum requires the explicit terminal
volume factor and its separately retained vacuum contribution.

For a complete polynomial insertion \(Q_m\), possibly mass-dependent,
equations (2), (5) and the exact product rule imply
\[
 \boxed{\begin{aligned}
 |\langle Q_m\rangle_m|
 &\le
 \left(\frac{m+8}{1+m}\right)^{6V}\|Q_m\|_2,\\
 |\partial_m\langle Q_m\rangle_m|
 &\le
 \left(\frac{m+8}{1+m}\right)^{6V}
 \left[
 \|\partial_mQ_m\|_2+
 6V\left(\frac1{m+8}+\frac1{1+m}\right)\|Q_m\|_2
 \right].
 \end{aligned}}
 \tag{10}
\]
The subscript \(2\) in this paragraph is the exterior radius, not
the row Euclidean norm in (2). The full polynomial \(Q_m\) here is
an insertion, not a substituted action or reduced field space.
To obtain (10), each degree-\(2k\) term of its coefficient norm
carries \(2^{2k}\); its evaluation carries at most
\((m+8)^{-k}\) relative to the vacuum bound. Hence its relative
factor is at most \(1/[4(m+8)]^k\le1\). The derivative numerator
has the additional factor \((6V-k)/(m+8)\le6V/(m+8)\).

On a real interval \([m_-,m_+]\) with \(m_->-1\), both prefactors
in (10) are bounded by their displayed values at \(m_-\). This
gives an explicit input to a full terminal density-and-source
comparison. It permits arbitrary spacetime gauge spectators and
retains every polynomial degree and contact. Its exponential
volume dependence remains. A fixed terminal volume makes it a
finite constant; it does not establish uniformity when that terminal
volume is also sent to infinity.

No Ward determinant lower bound, critical root, repeated physical-output
membership or new milestone point follows from (2)--(10).

## 6. Exact finite replay

The companion [verifier](verify_complete_mass_marks.py) uses rational
arithmetic on four complete twelve-generator affine skew families.
They include noncommuting full-rank and kernel controls, a sharp aligned
case, and a fully singular constant matrix with its saturated coefficient
retained. Every one of the 4,096 original source labels in each family
is checked, including all odd zeros.

The executed [certificate](complete_mass_marks_certificate.json) records
131,072 derivative inequalities, 8,192 beyond-degree vanishing checks,
768 sharp equalities and two zero-partition saturation controls. An
independent determinant elimination checks the full Pfaffian-square
polynomial at thirteen exact masses per family, giving 52 determinant
identities. All tests passed. These finite specimens verify their
algebra and signs; the written argument proves the general complex
matrix bound and its application to the original Wilson measure.
