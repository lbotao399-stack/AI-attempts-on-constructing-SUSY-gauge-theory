# Distinct analytic review of the complete-current logarithmic kinetic bound

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/actual_admissibility_4050`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Scientific input: `a539cdbd386742764ec36ba1e963eb8bededdca7`, tree
`b35ef6f10718326a06236506beaf14146032525e`.

**Decision: accept the frozen theorem at its stated bounded scope.**
The proof removes the standalone spatial-volume loss from the preceding
complete-current coefficient estimate. Its actual logarithmic source
ratio and the complete original Ward comparison remain unproved at the
needed cutoff rate. No actual numerator sign, admissible mass, or
milestone completion follows from this theorem alone.

The reviewed manuscript is
`complete_current_logarithmic_volume_cancellation.md`, exactly 12,689
bytes, SHA-256
`bb1c39aff8716c89571c699bc99e2491a879f15476b393adddc169042285423e`,
Git blob `7650a77d0d2774c2f840c1312ae7e6e48d88a436`.

The reviewer did not author the coefficient bound, averaging argument,
or source Jensen estimate. The coordinating author's constructive role
is disclosed in the manuscript. During review I requested explicit
Gauss-space/output-domain and positive logarithm-regularization
clarifications. Those clarifications are present in the frozen version.
This is internal AI analytic review, not external human refereeing or
formal proof-system verification.

## 1. Exact Wilson coefficient and complete operator domain

I independently expanded the denominator comparison and the coefficient
polynomial. For the original complete incoming highest-weight label,

\[
\begin{aligned}
&9n(n+1)(2\beta+n+2)-4(n+2)^2(\beta+n)\\
&\quad=(n-1)(14n+16)\beta+n(n+2)(5n+1)\ge0
\end{aligned}
\]

for every integer `n>=1` and every positive beta. This proves the
coefficient 9 against the inherited complete Wilson tail. The separate
`n=0` term is at most `4/beta^2`. Both conjugation signs, both link
orientations and both representation couplings are controlled by the
same bound. The ratio comparison uses the complete joint-Casimir
functional calculus; it does not replace the full multiplier by one
coupling channel.

The initial polynomial core is dense and contains arbitrary finite
representation content. The nonnegative logarithmic form controls the
closure of the difference on that form domain. No highest-weight cutoff
is introduced. The central one-link convolution commutes with the
independent gauge actions at both endpoints, so each one-link logarithm
preserves the original physical space. An isolated fundamental link
multiplier may have a gauge-covariant output; its norm is taken in the
larger original gauge-function space with both auxiliary matrix indices
retained. Its input is the complete physical source column. There is no
new physical state restriction or extra fermion.

## 2. Spatial averaging and complete spinor covariance

The complete source norm is the inherited identity

\[
\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2=N^3 Z_N c_2(t).
\]

The original point-probe formula has already been rewritten in this
norm with the spatially summed mark and its exact `1/N^3`
normalization. The argument does not assume that a fixed point probe
is separately translation invariant.

Spatial translations and cubic rotations commute with the transfer,
preserve its physical space and permute the spatial link logarithms.
The full marked current is spatially summed, and its four output rows
transform through the complete unitary spinor representation. Summing
all four squared row norms therefore makes the logarithmic moment
invariant. The common polar unitary is equivariant because both of its
positive factors are equivariant. The antiperiodic temporal boundary
does not break these spatial symmetries. Reversal of a link orientation
does not change its central convolution logarithm.

Hence each of the `3N^3` links has the same logarithmic moment in this
specific full current state. The exact coefficient becomes

\[
\frac9\beta\frac1{3N^3}=\frac3{\beta N^3}.
\]

For another source without these symmetries, only the link-averaged
statement is established. The manuscript makes this boundary explicit.
Tensoring the complete column with the full fundamental identity
multiplies both its squared norm and the comparison denominator by
exactly two; this factor is retained in the displayed result.

## 3. Noncommutative logarithm order

The imported complete density inequality gives the order of two
positive injective contractions after normalizing by
`lambda_0^(3N^3) exp(18N^3) (m+7)^(6N^3)` on the transfer side.
Operator-logarithm monotonicity then gives the manuscript's equation
(12). Commutativity of the transfer with the convolution is not assumed.

The operators need not have bounded inverses. The positive functions
`log((1+epsilon)/(x+epsilon))` on `0<x<=1` increase to `-log x`
as epsilon decreases to zero. Applying their ordered operator versions
and taking the increasing quadratic-form limit establishes both the
order and the necessary form-domain inclusion. The finite short source
norm and the retained positive left transfer power make the expectation
of `|log T|` finite: its low-eigenvalue factor is
`x^(t-4)|log x|`, bounded near zero. Thus the form comparison is
legitimate on the entire source column; it is not a merely formal
logarithm identity.

## 4. Jensen normalization and exact thermal powers

On the positive transfer spectral measure weighted by the complete
squared column, exponentiating `(t-4)(-log T)` removes exactly the
squared left factor. Its expectation is

\[
\frac{\displaystyle\sum_a
\|(TT_{\chi_a}T)T^{(N-t-4)/2}\|_2^2}
{N^3 Z_N c_2(t)}.
\]

Scalar Jensen therefore gives the logarithm divided by `t-4`, with
the entire right thermal arc retained. The transfer need not be a
contraction before normalization: a scalar rescaling changes the
logarithm of this ratio by exactly `-(t-4) log(scale)`, canceled by
the corresponding logarithmic transfer normalization. There is no
unjustified assumption that the ratio's logarithm alone is positive.
The complete bracket in equation (14) is nonnegative by the operator
form and Jensen inequalities.

The extensive density terms are exactly proportional to `N^3`.
Dividing by the complete spatial link count cancels that factor. This
does not improve the previous squared-Casimir bound by an unsupported
step; it uses a different, weaker kinetic weight that directly
controls the squared coefficient error.

## 5. Scientific scope and finite replay

The result retains the actual denominator, complete Majorana space,
all spinor outputs, all link representations and the same common
polar presentation. The link multiplier is the explicitly displayed
bare multiplier in that presentation. It is not identified with the
polar transform of every original composite insertion. Differentiating
that presentation later would require differentiating its unitary.

The bound still contains the actual shortened/full source-norm ratio.
Its needed cutoff rate has not been proved. The complete electric
differential terms, other Ward defects, original source derivatives,
cubic terms and normalization derivatives have not been replaced by
this one coefficient difference. No actual full `N=36` integral was
performed. No conclusion for the unit running coefficient, or any
other fixed positive running coefficient, follows without the remaining
source estimates.

I inspected the verifier and independently reran it against the pinned
source bytes. Its three grouped exact checks and four provenance
checks pass. The two-dimensional noncommuting matrix fixture retains
all its entries and four rows; it tests the stated operator/logarithm
algebra and is explicitly not a finite physical lattice. The author's
initial structural-symbolic equality failure is retained and corrected
by expanding the exact difference to zero. It did not change the
analytic theorem.

The separate replay is `independent_replay.json`. It adds no primary
scientific count beyond the author's three groups. All manuscript,
verifier, source and replay bindings are recorded in the adjacent
review receipt. No canonical file, criterion, weight or score was
changed by this review.
