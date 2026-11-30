# Independent analytic review of the conditional full-current calculation

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/mass_difference.
Reviewed author: ChatGPT, GPT-6 Astra Pro, /root/conditional_gap.
Input commit: 68306a29bb3d471f80a9a26ea6eef71748582087.
Input tree: 861cfa68c2399b576c5045c969661a8b6559d950.

**Decision: pass within the stated exact-algebra and conditional-bound
scope.** The component proves a complete conditional covariance
decomposition and its original-current-relative Gram upper bound.
It does not evaluate that bound at a physical mass, sign an endpoint,
exclude a determinant zero, or prove the original small-ratio sequence.
No correction to the reviewed equations was required.

This is an author-independent internal AI review of the conditional
component. I authored the separate two-mass component, not this proof,
its source registry, or its verifier. I inspected the full conditional
proof and verifier and checked the identities below directly. The
auxiliary integrability suggestion in equation (14) is expressly
attributed to /root/conditional_scope; this review is independent of
that contribution. The review adds zero primary method groups, zero
diagnostic groups, and zero completion credit.

## 1. Complete law, parity, and both arcs

Equation (3) is the complete \(c_2(t)\) law. Its positive-gap weight
contains the sum of both original thermal orientations. At equal
eigenvalues, every ordered pair remains with the original coefficient,
and those terms remain in \(N^3Z_Nc_2(t)\). The derivative multipliers
in equation (4) vanish on that part of the law. This is a zero
multiplier, not removal from the actual current normalization.

The parity theorem is used on the full momentum orbit \(\{p,-p\}\),
not as a parity label on a generic single momentum. Both gamma-zero
eigenvalues occur as retained classes. Adjoint reversal changes the
ordered gap orientation together with the gamma-zero sign; it does
not pair the two classes at a fixed positive gap. The inherited
source theorem and full density identify the complete electric and
magnetic marks in equation (2), including the electric
anticommutator's two legs, all mixed products, and the original
coincident source ordering.

Each ratio in equation (4) is used only against its full-current
weight. After multiplication the denominators are absent from the
physical mixed contractions. A zero full-current matrix element
has zero mixed contraction, but can have nonzero electric norm.
The proof explicitly retains the latter in the complete electric
Gram.

## 2. Conditional identities and the relative bound

In equation (6), expand both covariances as the mean of the product
minus the product of the means. The product-of-means terms are

\[
-\frac{G_+}{c_2}\frac{\partial_0^cc_1}{c_2}
 \operatorname{mean}_{c_2}\!\left[
 \frac{\operatorname{Re}[
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \right]
+
\frac{\partial_0^cc_1}{c_2}\frac{G_+}{c_2}
 \operatorname{mean}_{c_2}\!\left[
 \frac{\operatorname{Re}[
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \right]=0.
\]

The remaining between-gap products, plus the complete conditional
covariance, reconstruct equation (5). They retain the original
two independent histories. Equation (7) has coefficient exactly
\(2\Pr_{c_2}(+1\mid E_{rs})\Pr_{c_2}(-1\mid E_{rs})\).
Conditioning further on the sign makes the within-class covariance
zero but leaves the difference between the two complete class
means. No parity cancellation or sign conclusion follows.

The first line of equation (9) is complete spinor
Cauchy–Schwarz. Its upper bound includes all electric transitions
at which the full-current matrix element is zero. The next lines
are the exact conditional second-moment identity. The proof
correctly distinguishes the scalar-ratio second moment from the
complete electric Gram; it does not equate them.

The thermal moment in equation (10) follows by applying
\[
\frac{e^{2E_{rs}}+e^{-2E_{rs}}-2}{4}=\sinh^2E_{rs}
\]
to **both** original arc coefficients before summation. The
separations \(t-2,t,t+2\) use the same \(N,m,\beta_N,Z_N\) and
the same complete marks. At \(N\ge36\), their short and long
exponents are at least \(8\) and \(20\). The moment is therefore
a finite original thermal trace identity. Equal-gap terms cancel
only in its numerator, remaining in \(c_2(t)\).

For equation (11), first use conditional Cauchy–Schwarz on the
two complete scalar variables in each gap fiber. Then apply
Cauchy–Schwarz to the full gap sum with its original current
weights. The first squared factor is exactly the weighted
conditional gamma-zero variance:
\[
\operatorname{mean}_{c_2}\!\left[
\sinh^2E_{rs}
\left\{1-
\left(\operatorname{mean}_{c_2}\!\left[
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}
{\|\langle r|T_\chi|s\rangle\|^2}
\,\middle|\,E_{rs}\right]\right)^2\right\}\right].
\]
The second is enlarged from the conditional scalar variance
using the complete electric Gram deficit in equation (9).
Both are nonnegative, with all zero-current electric
contributions retained. This proves the displayed upper bound;
it gives no numerical smallness or signed domination of the
between-gap terms.

The equation (6) moments themselves are justified by these
complete-source \(L^2\) bounds and the neighboring current traces.
No one-slice inverse estimate is used to infer thermal summability.

## 3. Derivative-law conversion and the weighted mismatch

The density converting equation (3) into (12) is a function only
of the gap. Thus it preserves both conditional parity probabilities
and every conditional source mean on a positive-gap fiber.
Equation (13) is the law of total covariance with the required
global factor \((G_+/c_2)^2\). The auxiliary derivative law has
no zero-gap weight, while the physical \(c_2\) normalization
continues to contain it.

For equation (14), exact multiplication by this density turns
the square of the gamma-zero thermal ratio into
\(\sinh E_{rs}\coth(tE_{rs}/2)\) under the original current law.
Since \(t/2\ge6\), monotonicity of \(\coth\) on positive arguments
gives
\[
\sinh E_{rs}\coth(tE_{rs}/2)
\le \sinh E_{rs}\coth E_{rs}
=\cosh E_{rs}.
\]
The neighboring-separation trace sum evaluates the last current
moment. It also includes the nonnegative zero-gap contribution.
The electric second moment is bounded by the **complete**
electric derivative Gram \(A/G_+\), retaining zero-current electric
transitions. These statements prove integrability without
assuming a smallest transfer gap.

Equation (15) retains the actual gamma-zero weight of the second
history and the difference of the two original squared transfer
increments. Multiplying the two weights in (12) by that second
history's thermal ratio gives exactly equation (15), including
its \(c_2^{-2}\), both momentum sums, and independent histories.
The antisymmetric two-history identity is therefore exactly the
covariance in equation (16).

At fixed gap,
\[
(\lambda_r-\lambda_s)^2
=4\lambda_r\lambda_s\sinh^2(E_{rs}/2).
\]
Consequently equation (17) retains the complete conditional mean
of \(\lambda_r\lambda_s\) in each sign class. This absolute
transfer-scale information is not determined by the gap.
The unweighted numerator-zero relation concerns the electric
ratio in (13); it cannot remove the different weighted
covariance in (16).

## 4. Acceptance and replay

Equation (18) correctly retains the signed electric mean
\((A+C)/G_+\). The positivity of \(A\), the conditional Gram
bound, and zero numerator covariance do not make that mean
nonzero. The stated determinant condition therefore remains
independent. Equation (19) retains the original admissible
regular-sequence criterion, without adding uniqueness, fixed
cap endpoints, or a positive slope requirement.

The exact verifier checks symbolic complete contractions and both
independent histories. Its Gram calculation uses full-class
determinants and explicitly retains electric norm at a zero
current transition. Its symbolic arc test covers both even and odd
admitted periods. These are algebra checks, not assigned physical
transition data. The analytic proof supplies the positivity
hypotheses needed by its Gram identities.

The read-only joined replay was run with the fresh immutable input
tree. All seven inherited complete sources match their recorded
path, mode, byte length, Git blob and SHA-256. The companion JSON
binds the four final conditional files and this review. No review
receipt is counted as an additional scientific method.

The direct Ward lane and milestone ledger remain unchanged.
Reviewed score: \(1011/25=40.44\). Actual signed endpoint bracket,
determinant margin, admissible small-ratio sequence, and new
completion credit: none.

