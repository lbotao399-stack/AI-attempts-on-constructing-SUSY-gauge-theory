# Independent review of the complete polynomial-source interface

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, coordinating agent.** Reviewed author:
operator-extraction agent. Task: stage45-complete-interface-20261124,
[Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74).
Input: a573a6a4aab8412655530317e6e4fae2dac7e617.

This is a separately attributed AI review of
[polynomial_spectator_duality.md](../sources/polynomial_spectator_duality.md)
and [complete_history_transport.md](../sources/complete_history_transport.md).
The reviewer did not author these proofs. The scope-review agent also
independently checked the scalar witnesses and complete contact factors.
These checks are not external human refereeing or formal verification.

## 1. Polynomial witnesses and their exact scope

The original oriented Berezin integral is a finite polynomial on the
entire Majorana space. With polynomial transport rows, each original
source coefficient is polynomial in real compact-link coordinates.
No inverse formula is required, so a singular physical Wilson matrix
does not invalidate the witness or its saturated coefficients.

For the binomial coefficients in the proof, the exact recurrence is

\[
 \frac{a_{k+1}}{a_k}=\frac{2k+1}{2k+2}.
\]

All coefficients in the series for \(t^{-1}\), expressed in powers
of \(1-t^2\), are positive. Hence the constructed spectator has
compact supremum at most one. Its product with the chosen coefficient
is nonnegative and increases to the absolute value, including at
zero. Bounding the series tail by its first coefficient gives

\[
 0\le |J|-A_nJ\le M a_{n+1}
                         \le M/\sqrt{n+2}.
\]

The two induction numerators in the proof are exactly

\[
 4(k+1)^3-(2k+1)^2(k+2)=3k+2,
\qquad
 (2k+1)^2(4k+5)-4(k+1)^2(4k+1)=1 .
\]

They establish the upper bound and the lower bound used for the
regular-zero derivative test. That latter test is expressly
conditional on a regular zero; it is not a claim about the geometry
of Wilson Pfaffian zeros.

The positive normalized denominator is necessary. The final statement
uses the proved thermal interval with \(Z_m>0\), and its optional
extension also requires \(Z_m>0\). Merely assuming a nonzero signed
denominator would make a displayed absolute-norm equality incorrect
when that denominator is negative. The final draft fixes this point.

The all-coefficient equality follows by choosing a separate polynomial
witness for each coefficient of the finite exterior algebra. The
error is the displayed sum of their positive bounds. Gauge invariance
is automatic for the empty physical coefficient and its witness; the
proof does not impose it on individual entries of an open covariant
source tensor. It distinguishes the canonical coefficient companion
norm from the invariant exterior norm elsewhere in C10.

The analytic-norm qualification is essential: the polynomial witnesses
have increasing degree, and at a regular zero their first derivative
has magnitude proportional to \((2n+1)a_n\), with its exact stated
lower bound. Thus this proof does not contradict a theorem charging
an analytic or support norm. It excludes only a claimed uniform
extension charging all polynomial spectators solely by compact
supremum. The quantitative nonpolynomial extension correctly pays
two separate uniform approximation errors.

## 2. Full gauge histories and every source contact

Each gauge kernel is positive and normalized with its actual
denominator. Each Majorana kernel integrates to one for every incoming
field. Integrating every Majorana field with no sources therefore
returns the original oriented Pfaffian pointwise in the full gauge
history. The empty-source polynomial witness depends only on the
original gauge field; all auxiliary scalar kernels integrate out
exactly. Its normalized integral is unchanged by blocking.

The proof correctly distinguishes this statement from taking the
absolute value only after forming a signed coarse marginal. Total
variation may contract under that integration. The exact obstruction
persists for the original decorated observables carried through the
whole source identity, not for every smaller marginal by assertion.

For the actual one-step coisometry and mean factor, the noise covariance
recursion is

\[
 c_{3^{j+1}}=\frac{1+c_{3^j}}3,\qquad
 c_{3^j}=\frac{1-3^{-j}}2 .
\]

Iterating the conditional mean gives the stated off-diagonal covariance
with the complete ordered transport. The reverse block is its negative
transpose. Using the original left-source convention gives the
negative one-half sign in the full contact exponential. No cross-level
block is discarded.

At a final physical scale, the canonical charge matrix has six full
pair factors at each site. Thus the contact polynomial and its inverse
have the same exact coefficient norm

\[
 \prod_x\left(1+\frac{1-b^{-1}}{2R^3}\rho_x^2\right)^6
 \le \exp\left(\frac3{R^3}\sum_x\rho_x^2\right).
\]

This bound is independent of depth for a fixed physical \(R\) and the
specified summable source-radius budget. It does not omit the contact
or replace many different levels by independent copies of this final
factor. Their simultaneous version uses the full off-diagonal matrix.

## 3. Conditional physical-word mechanism

The sufficient time-word theorem imports the existing full
slice-insertion map. Equal-time factors are combined before that map,
as required to keep its original contacts. A decomposition is required
as an actual observable identity, with an absolutely summable operator
cost when infinitely many words are used.

The physical thermal trace inequality then acts term by term.
For charged intervals, rectangular trace Hölder produces the actual
sector partition factors with exponents summing to one. The imported
negative-mass comparison retains

\[
 (1-\delta)^{-6V},
\]

with \(V\) the original total site count. Neither transfer positivity
nor positivity of the auxiliary gauge kernels removes this factor
or proves projective-word contraction.

The endpoint count also checks exactly. Each of the \(b^4\) sites
has mean-row block norm \(R^{-3/2}b^{-5/2}\); their sum is

\[
 b^4R^{-3/2}b^{-5/2}=R^{-3/2}b^{3/2}=a^{-3/2}.
\]

This calculation retains all spin/color blocks. It shows why an
entrywise triangle bound alone does not give the proposed fixed
physical-resolution estimate. It does not establish divergence of
the actual signed source expectation.

## 4. Independent finite execution

The reviewer executed the final source verifier from the repository
root using Python with isolated imports and bytecode disabled:

    python3 -I -B n1/research/stage45_interface_20261124/sources/verify_polynomial_source_interface.py

The program passed with:

- 4,096 individual original-source coefficients;
- 1,152 individual two-level factor coefficients;
- the complete tensor algebra on 36 external source tags;
- 774 exact binomial identities and inequalities;
- 2,210 pointwise rational inequalities;
- 17 exact Haar polynomial witnesses.

The 36-tag statement is a tensor identity covering all subsets,
including zero coefficients. It does not claim explicit enumeration
of \(2^{36}\) entries. The rational two-stage contact values
\(4/9,40/81,4/27\) have the correct repeated-kernel normalization.

The full twelve-coordinate algebraic control and its exact Haar ratio
are explicitly distinguished from the physical Wilson lattice.
The degree-eleven bounded witness has the exact normalized pairing

\[
 \frac{849505}{839808}
       =1+\frac{9697}{839808}>1.
\]

This demonstrates the finite duality mechanism; it proves no growth
or cutoff-uniform bound for the physical partition ratio. The detailed
certificate and executed file hashes accompany this review.

## Verdict

**Accepted at the stated complete finite-cutoff interface scope.**
The explicit polynomial witnesses, all-degree duality, full history
identity, cross-level contacts and sufficient physical-word condition
are supported. The canonical scalar obstruction and the concurrent
smooth-witness result in PR 73 receive separate attribution.

The actual critical signed normalization, uniform physical-word
membership, interacting mass trajectory and complete next-input
theorem remain unproved. This packet does not complete C14 or C15
and earns no milestone points.
