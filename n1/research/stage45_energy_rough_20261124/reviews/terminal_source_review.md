# Independent review of the Gaussian holonomy and terminal source estimates

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.**
**Reviewer: ChatGPT GPT-6 Astra Pro, independent scope/review agent.**
This is a separately attributed AI mathematical review, not human
acceptance. Task `stage45-energy-rough-20261124`,
[Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
bounded child of Issue 72. Immutable inherited input:
`8316bf4e302d1e3c734f433907e174c983628666`.

## 1. Verdict

**Pass at the exact stated scopes.** I independently read
[gaussian_holonomy_factor.md](../sources/gaussian_holonomy_factor.md)
and [complete_terminal_energy_bound.md](../sources/complete_terminal_energy_bound.md),
reopened the inherited all-depth reference budgets, terminal local-upper
normalization and complete terminal source interface, checked the original
C10 norm definition, and replayed the finite certificate with `--check`.

The first theorem bounds the actual eliminated Gaussian scalar only
on flat histories. The second theorem proves complete polynomial
estimates for the actual positive terminal reference and gives explicit
sufficient tests for a physical-density comparison. Those tests are
not asserted for the generated density.

## 2. Actual complete trace atoms and flat holonomies

The Gaussian note uses the actual frozen centered Hessian, not the
distinct stationary Hessian. Its Pfaffian logarithms belong to lifted
fine operators. Their scalar constants, positive branches and identity
endpoints are the ones in the inherited exact split.

The covariance argument acts on complete Hessian blocks, complete
covariant path atoms and their full matrix products. Geometric word
cutoffs, complete finite powers, the entire long remainder and closed
traces preserve the endpoint transformation law. No claim that an
individual coordinate Taylor coefficient is invariant is needed. No
averaging construction or replacement field map is used.

On the flat set the stationary force vanishes and the proved local
uniqueness gives \(U_{*,j}=E_j\). The direct Pfaffian trace atoms at
that actual staircase therefore suffice. Their norm is covered by
the larger inherited full substitution budget.

Every declared support retains both endpoints of every gauge variable,
its complete paths and its winding information. A support containing
fewer than \(N_{\min}\) vertices cannot contain a winding cycle.
Flatness and gauge invariance then make that complete atom equal to
its identity-background value. This is an equality of real complete
functions; it is not a new estimate on their Taylor coefficients.

The inherited coarse root conversion contributes the factor 81. Taking
the difference of two values contributes two. At each eliminated level
the resulting bound is therefore exactly the displayed factor 162
times its coarse volume and exponential support suppression.

## 3. Scale sum and exact vacuum factor

I checked the common-exponent estimate directly:

\[
e^x\ge\frac{x^5}{5!},
\qquad
\sum_{\ell\ge0}3^{-\ell}=\frac32,
\qquad
\sum_{\ell=0}^{J-1}3^{4\ell}
e^{-a_{\rm ext}3^\ell N_{\min}}
\le\frac{180}{(a_{\rm ext}N_{\min})^5}.
\]

Consequently the complete constant is

\[
2\cdot81\cdot180=29160.
\]

The exact identity-background product retains every \(k(g_j)\), frozen
Gaussian determinant and lifted Pfaffian. No uniform bound on that
vacuum product is asserted. It cancels only in a ratio formed from the
same original unnormalized density.

The unlifted terminal operator is never placed inside these logarithms.
Its zeros and all complementary Pfaffians remain in the terminal
polynomial. The result is uniform in the number of eliminated levels
at fixed terminal geometry, not a thermodynamic bound.

## 4. One terminal energy comparison and the signed denominator

The energy theorem uses the same scalar function \(S\) in both
integrals of the inherited tempering comparison. From
\(S\ge aE\) and \(0\le\kappa<a/2\), the exact maximum is

\[
\sup_{x\ge0}x^\alpha
 e^{-(a/2-\kappa)x/g^2}
=\left[\frac{\alpha g^2}{e(a/2-\kappa)}\right]^\alpha.
\]

This proves the full moment bound with one factor \(s^{-d}\).
That factor belongs to the whole fixed terminal integral; it is not
a local probability or a repeated charge for ultraviolet collars.
The order-zero term is treated separately as one.

For a real multiplier bounded on the entire compact terminal domain,
the proof first estimates the unnormalized positive temporal event
and negative error. The sufficient coupling and denominator bounds
are exactly

\[
g\le e^{-4K}g_*,
\qquad
Z_{\mathrm{ref},f}\ge e^{-K}zZ_g,
\qquad
Z_{\mathrm{ref},f}/Z_{g,f}\ge e^{-2K}z.
\]

The factor \(e^{-4K}\) follows from squaring the required bound on
\(\sqrt g\). This argument does not assume positivity of the physical
Pfaffian at each field. The whole-domain hypothesis on the multiplier
is expressly not inferred from the flat Gaussian result.

## 5. Full exterior polynomial and the unchanged C10 density

The complementary-Pfaffian bound is \(M^{n-r/2}\) for every retained
fermion degree \(r\), including its value one at complete saturation.
It applies through physical zeros without an inverse. Applying it
before the source sums and the positive gauge integral gives the
complete reference-polynomial estimate at \(h=M^{-1/2}\).

The physical comparison requires the displayed energy envelope for
both the entire source polynomial and its exact empty-source
difference from one. Its half-denominator test then gives the stated
physical denominator and full normalized generating bound. The real
physical domain and real scalar vacuum are explicitly specified for
the ordered positivity statement; the complex version is only a
nonvanishing disk estimate.

The example of a scalar coefficient bounded by \(\lambda E\) correctly
has a denominator-error cost proportional to
\(\lambda/[e(a/2-\lambda)]\), with no additional coupling power.
Small coupling does not make a fixed classical quadratic remainder
small by itself.

I also checked the added C10 conversion against its frozen definition.
That definition takes the compact gauge supremum after the complete
projective exterior norm. The reviewed hypothesis keeps the same
source and commuting-coefficient aggregation. The conversion retains
the full required radius \(H\), the actual \(\pi_j\) lower bound,
the factor \(2^n\) in the reference measure, and the entire quadratic
exponential bounded by \(e^{nH^2(M+2)}\).

The pointwise energy maximum and \(E\le E_{\max}\) give equation (20)
of the source note. Combining that estimate with the physical
denominator and the original lower bound on \(Z_g\) gives exactly its
equation (22), including both \(e^{2K}\) and the complete
\(E_{\max}/g^2\) exponent. The original scalar vacuum cancels at the
final normalized ratio. No smaller radius or merely integrated
source estimate is substituted for the complete radius-\(H\) input.

## 6. Exact finite replay

I read and executed
`python3 -I -B n1/research/stage45_energy_rough_20261124/sources/verify_gaussian_holonomy.py --check`.
The command passed and compared the generated certificate bytes
without writing any file.

The verifier SHA256 is
`bcab1623202c16a3cf3bc260227e83770e2b262d13176f25dbce2a5e7eae45ea`.
The certificate SHA256 is
`17cca71eed774a48ce8e5c62d31117e4e60825b8bd40cfd5832590e669714466`.
The certificate also pins both reviewed proof files.

Its exact checks include 18 complete covariant cycle cases with all
twelve internal coordinates, 180 closed-trace coefficients, 36 full
determinant evaluations, 149,796 four-dimensional directed words,
3,668 winding cases, and 12,320 signed bounded-multiplier cases.

These finite kernels are controls of the stated trace and weight
identities, not an additional physical four-dimensional Wilson
calculation. The checks do not establish the infinite-level theorem,
actual generated scalar membership or a complete physical source
dictionary. The analytic theorems, including their full polynomial
degree coverage, are reviewed separately above.

## 7. Gate boundary

The missing inputs remain the complete generated off-flat Gaussian
and interaction envelopes, the exact empty-source smallness test,
physical source/composite transport at the required radius, and
membership of the actual mass trajectory in the displayed reference
domains. A bound for the fixed positive reference alone does not
establish them.

**Neither C14 nor C15 is complete, and no B08 trajectory is supplied.
This review supports zero new points; the Wilson score remains 40.**
