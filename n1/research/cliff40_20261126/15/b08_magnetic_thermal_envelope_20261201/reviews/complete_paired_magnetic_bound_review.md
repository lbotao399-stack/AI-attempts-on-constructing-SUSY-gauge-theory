# Independent review of the complete paired magnetic bound

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_audit`.
Original task `cliff40-15`, Issue149, Wilson–Majorana B08.3.
The main calculation is by `/root/admissibility`; this reviewer independently
derived the pair normalization and executed a different exact positivity
check. This is internal AI review, not external refereeing or formal
proof-assistant verification.

## 1. Decision, accepted files and scope

The final author artifacts inspected and replayed in this review are:

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `complete_paired_magnetic_bound.md` | 11056 | `533b9e899eb72ac13e8be6a805e96a91da39dd522ea2ca8986948d0cb7ac268c` |
| `verify_complete_paired_magnetic_bound.py` | 9496 | `8e6107bb829d7c3c453b05c420597d735a38c6aa06295e00876832794a2e4062` |
| `paired_magnetic_bernstein_certificate.json` | 56076 | `7e008046db9a68c8583a2513f96e0208fba072a795e464606c788af261e451a7` |
| `paired_magnetic_bound_receipt.json` | 3402 | `11643dc28fc16225050c8cdcdda7690ddacafaed5f300e8b74f5e67d47c7e2f4` |

The scalar improvement and its application to the complete physical
magnetic derivative are mathematically sound under the cited, unchanged
full-source transfer theorem. The resulting strict bound is

\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{31}{5(1+m)t},
\qquad t=N/3\ge12.
\]

The corresponding original electric row obeys

\[
A+C>-\frac{31}{20(1+m)t},
\qquad
\frac{A+C}{c_2(t)}>
-\frac{60264}{12955N c_2(t)}
\]

on the stated signed cap. These are bounded actual integrated results.
The right-hand side is negative and retains the actual current divisor.
It supplies no positive row margin, numerator sign, admissible mass or
new completion credit. No original scientific status changes.

This review imports the already reviewed source identities in
`b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md`,
especially equations(3)–(14). It does not reaward their full canonical
anticommutation proof, complete magnetic norm or source-transfer theorem.

## 2. Full source, normalization and paired traces

The inherited normalized magnetic source is the entire spatially summed
four-spinor source. Its full two-step mark is T times that source times T.
The pairing matrix in the one-slice density, all occupation sectors,
all color and spatial cross terms in the inverse spatial matrix, and
all four clover leaves remain. Its complete squared row bound is

\[
\sum_a\widehat{\sum_x\chi_a^B(x)}^{\dagger}
       \widehat{\sum_x\chi_a^B(x)}
=\sum_a\widehat{\sum_x\chi_a^B(x)}
       \widehat{\sum_x\chi_a^B(x)}^{\dagger}
\preceq\frac{24N^3}{1+m}I.
\]

The complete coherent adjoint relates the four sources by the inherited
unitary spinor matrix. Therefore, after summing all four outputs, the
squared source matrix element between two complete transfer eigenstates
is unchanged on exchanging those states. This identity is essential to
the improvement. It would generally fail for a selected spinor output.

For r greater than s, the full derivative weight of both original
thermal arcs is

\[
\frac12(rs)^{t-1}(r^2-s^2)(r^t-s^t)
=\frac12r^N x^{t-1}(1-x^2)(1-x^t),
\qquad x=s/r.
\]

The two powers of each transfer eigenvalue contributed by the complete
two-step mark are included. This verifies the exponent t minus one;
using the exponent t minus three from an unnormalized mark here would
be incorrect.

The derivative has original prefactor1/(N cubed times Z). Factoring
the displayed one half leaves prefactor1/(2 N cubed times Z) in the
sum over unordered unequal-eigenvalue pairs. Since

\[
r^N x^{t-1}(1-x^2)(1-x^t)
=(r^N+s^N)
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}},
\]

the equal exchanged source squares assign one r-to-s and one s-to-r
row term to each pair. The sum of these paired r-to-the-N and
s-to-the-N contributions is bounded by the complete row-square
bound times the full partition

\[
Z_N=\sum_r r^N.
\]

Equal eigenvalues are retained with zero derivative. The diagonal and
equal-eigenvalue terms may be added only in the positive upper bound;
they are not discarded from the physical observable. Every state at
every allowed common spatial momentum remains. No separate gauge
histories in the original numerator or determinant are identified.

This proves the improved factor12/(1+m) multiplying the exact scalar
supremum. It needs no separate normalization of the largest transfer
eigenvalue, no ratio to another partition and no passage from a
conditional Haar estimate to an integrated-current estimate.

## 3. Exact scalar bound at every required period

For the existing scalar function

\[
f_t(x)=\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}},
\qquad 0\le x\le1,
\]

convexity of the hyperbolic sine gives the pointwise comparison

\[
t f_t(x)\le12 f_{12}(x^{t/12}),\qquad t\ge12.
\]

For example, this follows directly by applying
sinh(a times z) greater than or equal to a times sinh(z) for a at
least one and z nonnegative, with a equal to t/12 and z equal to
minus log x. The same remaining positive factor is
x-to-the-t times(1 minus x-to-the-t)/(1 plus x-to-the-3t).
Endpoint values follow by continuity.

The claimed strict rational envelope reduces exactly to

\[
31(1+x^{36})-720x^{11}+720x^{13}+720x^{23}-720x^{25}>0
\]

on the closed unit interval. I checked this independently using a
Sturm chain constructed from integer and rational arithmetic, without
importing the author's checker or using a floating-point root solver.
The chain has26 polynomials, starts in degrees36 and35, and ends in
degree zero. The sign-variation counts at both endpoints are12.
The original polynomial has values31 and62 at those endpoints.
Hence there is no root on the interval and its sign is strictly positive.

The executable is `verify_magnetic_bound_sturm_independent.py`; its
actual output is `magnetic_bound_sturm_independent_receipt.json`.
The full primitive integer chain has SHA-256
`c7ae4f4a103372333554b2d58ea8fa04770c33abdafaadbc01c29e0b75ef1b09`.
The additional chain for64 times the polynomial minus one independently
verifies the stronger published floor1/64: it also has26 polynomials,
12 variations at each endpoint, and positive endpoint values1983 and3967.
Its chain SHA-256 is
`d63373bb9349c24b8f8bc2b98aa64e94f6eb367431e05f6939ad23db6357e90c`.
This verifies one finite polynomial statement, adding zero primary
scientific groups to the author's count. The preceding analytic
comparison supplies the uniform quantifier over all required t.

Consequently

\[
\sup_{0\le x\le1}f_t(x)<\frac{31}{60t}
\]

and the full physical bound in Section1 follows.

## 4. Exact maximizer and disclosed assistance

I supplied the following optional maximizer characterization to the
author during review; root should separately check it if included in
the main theorem. It is not described as an independently reviewed
contribution of this reviewer.

\[
\frac{x f_t'(x)}{f_t(x)}
=(t-1)-\frac{2x^2}{1-x^2}
-\frac{t x^t}{1-x^t}
-\frac{3t x^{3t}}{1+x^{3t}}.
\]

All three subtracted terms are strictly increasing on the open unit
interval. The expression decreases from t minus one to minus infinity.
It has exactly one zero; since the positive function f_t vanishes at
both endpoints, that zero is its unique global maximizer. This gives
an exact algebraic specification at every integer t, without numerical
optimization. The uniform rational bound above does not depend on
this optional characterization.

## 5. Strict comparison and remaining gate

The earlier upper bound was

\[
\frac{24}{(1+m)(t+1)}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\]

The elementary inequality log(1 plus u) less than u shows the power
factor is greater than1/e, which is greater than1/3. For t at least12,
the old bound multiplied by(1+m)t is consequently greater than

\[
24\frac{12}{13}\frac13=\frac{96}{13}>\frac{31}{5}.
\]

The new bound is strictly sharper at every required cutoff, with no
decimal comparison or asymptotic substitution.

The source identity used in the author's common-zero consequence is
exactly equation(24a) of the pinned original derivative-Gram theorem:

\[
2\tau_1=-\partial_0^c\langle\chi^B,\chi^B\rangle_t
+\partial_0^c\langle\chi^E,\chi^E\rangle_t
+\partial_0^c c_2(t).
\]

At any zero of tau1, the magnetic derivative is the sum of the
strictly positive electric selfderivative and strictly positive
full-current derivative. Therefore the author correctly obtains

\[
0<-\partial_0^c c_2(t)
<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{93}{5(1+m)N}.
\]

The same theorem's equation(28) identifies original common numerator
and determinant zeros with simultaneous zeros of both electric
responses. Hence the condition applies to every actual common zero.
Its use is necessary-condition only: no physical mass violating the
bound has been produced, and the note claims none.

Completing the same full electric/magnetic square used in the inherited
proof gives the row consequence in Section1. It keeps both mixed
terms. The original possible-zero-set determinant formula remains an
identity involving this actual row divided by the positive complete
current derivative. A negative row lower bound cannot prove a positive
determinant margin. B08.3.3 and B08.3.5 remain open unless separate
actual-sign and admissibility proofs are supplied.

## 6. Executable replay and a corrected fixture scope

I ran the author verifier unchanged with the exact input snapshot:

```sh
python3 -I -B verify_complete_paired_magnetic_bound.py --repository-root /workspace/scratch/616d032239bf/susy-lattice
```

Its output matched the saved author receipt byte for byte. It checked
all592 Bernstein coefficients and every complete power reconstruction,
both original input Git blobs, and all declared rational thermal rows
at N equal to36,39,42,45. The full arrays include all four outputs,
the reverse arc and equal-eigenvalue rows. These are auxiliary algebra
fixtures, not a physical transfer construction or an interacting
Haar evaluation.

During review I found that the chosen antisymmetric unitary spinor
reversal, applied twice to one fixture column, returns the negative
column. Thus those arrays alone cannot be claimed to realize an
ordinary involutive operator-adjoint relation. The author corrected
the prose before freezing the artifacts listed above: the fixtures
check precisely the full four-output norm symmetry needed by the
pair-counting algebra, and do not assert a physical operator-adjoint
realization. The physical norm symmetry in the proof remains the
imported full-source theorem. No analytic estimate depends on the
fixture being a physical model.

The independent Fraction-only Sturm verifier also passed. It neither
imports the author's verifier nor reads the Bernstein coefficient
certificate. This review's executable checks supplement the explicit
analytic all-period argument and add no milestone credit.

Signed: `/root/scope_audit`.
