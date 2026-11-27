# Scope review of the thermal and complete-source continuation

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_strategy`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166,
Issue149, task `cliff40-15`.

**Decision: accept the five bounded proof notes at their explicitly stated
scopes. No new original atomic gate is complete. The accepted Wilson score
remains exactly \(1008/25=40.32\); the requested 40.33 is not established.**

This is a separately attributed internal AI scientific-scope review. The
reviewer authored none of the five proof notes and did not propose their
new mathematical statements. Analytic contributions shared between their
authors and other reviewers are disclosed below. This review is not
external human refereeing, a formal proof, or an audit of a future GitHub
publication. The companion snapshot pins the actual proofs, analytic
reviews, primary certificates and review controls used here.

The input acceptance files were independently matched to the freshly
fetched complete input tree. Their exact criteria and route records are
preserved in `input_acceptance_extract.json`, and the observations in
`input_acceptance_manifest.json`. The unchanged map has 75 original
milestones, 81 atomic gates and total weight 100.

## 1. The strongest new uniform kinetic statement

The complete thermal-holonomy theorem retains all original links, four
spinors, three colors and the antiperiodic temporal sign. Its heat trace
bound uses all three adjoint holonomy eigenvalues. One color always
retains the antiperiodic scalar heat trace; the other two are bounded by
the periodic scalar trace. The finite-dimensional Golden--Thompson trace
inequality and complete spatial closed walks give the stated product
bound. The original flat half-turn temporal holonomy attains it.

In particular, the ninth eigenvalue of the **entire** Hermitian kinetic
matrix satisfies

\[
\lambda_9(K)>
\frac{\log(36/35)}{1024N^2}>
\frac1{36864N^2}.
\]

The first eight eigenvalues are still present and may vanish. This is a
proved ordered kinetic eigenvalue bound, not an assumption of a physical
mass gap or a lower bound on the smallest physical Dirac eigenvalue.

The earlier complete heat trace, the full exterior-power identity and a
complete Schur-basis Jensen argument also give bounds on the kinetic
interpolation degree and on fixed-background vacuum mass-zero counts at
arbitrary negative mass. On the new closed tube

\[
-\frac1{36864N^2}\le m<0,
\]

the complete interpolation degree is at most four, and the original
fixed-background vacuum Pfaffian has at most four real mass zeros in
\([m,0]\), including algebraic multiplicity. These are zeros of the
background vacuum Pfaffian. They are **not** roots of the original Ward
numerator after its independent gauge integrations.

### Independent review of the exact trace supremum

The normalization reviewer suggested the additional exact trace
corollary, so I independently checked it rather than treating that
reviewer's own contribution as an independent review. The ninth-eigenvalue
bound leaves at most eight negative eigenvalues of \(K+m\) on the closed
tube. Since \(K\ge0\), each contributes at most \(2|m|\) to
\(|K+m|-(K+m)\). Therefore the complete correction trace is at most
\(16|m|\).

The actual flat half-turn temporal field has exactly eight zero kinetic
eigenvalues, with every remaining eigenvalue larger than \(|m|\) on
this tube. It attains every one of the eight contributions \(2|m|\).
Thus

\[
\boxed{
\sup_U\operatorname{Tr}\bigl(|K+m|-(K+m)\bigr)=16|m|.}
\]

At zero source, the same complete field attains interpolation degree four:
the eight zero coordinates give \((|m|z)^4\), and the full complementary
factor is nonzero. No coordinate is removed from either calculation.
The original flat background is used to prove attainment of a supremum,
not to replace the gauge ensemble.

The new negative endpoint extends beyond \(-1/(12N^4)\) only when
\(N^2>3072\), hence among admitted multiples of three starting at
\(N=57\). The two tubes have different conclusions: the old one has
specified normalized source bounds; the new one has degree and trace
control. This packet does not extend the old normalized bound to the
new tube. A specified mass \(-c/\log N\), with fixed \(c>0\),
eventually lies outside the new tube as well.

## 2. Exact coefficient positivity leaves a quantitative normalization task

The complete kinetic interpolation has nonnegative coefficients jointly
in its kinetic marker and compatible source probe. Its proof treats all
coefficients and noncommuting source Grams. The right-half-plane
zero-exclusion argument, its derivatives, and the removed regularizations
were independently reviewed in `normalization_analytic_review.md`.

At theta zero, integration preserves this coefficient positivity. The
original signed vacuum is exactly the even coefficient sum minus the odd
sum; the kinetic vacuum majorant is their sum. In particular its
original-normalized cost is exactly

\[
1+\frac{2\,\text{odd kinetic coefficient sum}}
{Z_N(m,\beta,0)}.
\]

The cost is at most four exactly when the odd sum is at most three fifths
of the even sum. Every positive source degree remains as an additional
nonnegative numerator term over this same original denominator.
Coefficient parity is not physical fermion parity, and the auxiliary
positive polynomial is not asserted to be a new local physical action.

The full twelve-coordinate compatible example has correction trace
\(8|m|\) tending to zero and fixed kinetic degree two, while its ratio
to its strictly positive original vacuum is at least \(1/m^2\).
This is explicitly an auxiliary matrix, not an asserted Wilson gauge
background. It proves that the trace and degree estimates alone cannot
supply the missing relative estimate, even in the compatible full-spinor
algebra. The majorant condition can be stronger than the original
absolute-vacuum sign condition.

No uniform odd/even imbalance or sufficient positive-source coefficient
bound is proved on a domain containing the actual tuned masses. The
original signed partition is never replaced by the sum of the positive
coefficients.

## 3. The physical current retains a real kernel-saturation obligation

The complete bare-zero Wilson kernel has dimension zero, four or eight.
In the eight-dimensional case all original plaquettes are central and all
clovers vanish. In the four-dimensional case this need not happen.
The newly constructed compact thermal Wilson field has exactly four
kernel coordinates and a nonzero complete four-tag current coefficient,
with

\[
w_0(U)=0,\qquad
P_{0,I}(U)\ne0,\qquad
\lim_{m\to0,\,m\ne0}
m^2\frac{|P_{m,I}(U)|}{|w_m(U)|}
=\frac{4096}{625N^8}.
\]

All original Wilson rows, all four output spinors, every clover leaf and
the original thermal sign remain. The full augmented-Pfaffian argument,
its source ordering and the complete kernel proof received separate
analytic review. This is an actual gauge-field obstruction to pointwise
vacuum-relative current domination and to the proposed current-Gram
domination by \(\operatorname{Re}D_W(0)\).

For any fixed gauge field, every coefficient of the stipulated complete
pure clover-current family has the sharper meromorphic statement

\[
m^{\min(k,2)}\frac{P_{m,I}(U)}{w_m(U)}
\quad\hbox{analytic at zero},\qquad |I|=2k\ge2.
\]

The two-source pole is at most first order; every higher even-source pole
is at most second order. This corollary was independently checked in
`current_pole_analytic_review.md`. Its fixed-gauge radii and bounds may
depend on that gauge configuration and cutoff. It does not supply a
gauge-uniform integrable majorant, and adding raw gluino rows changes its
stated source family.

The exact physical normalization of four current rows multiplies the
displayed residue by \(a^{-14}g^{-4}\). No positive physical power is
gained by treating that nonzero residue as a cancellation. The
configuration does not establish an integrated divergence or a nonzero
theta-interface coefficient. A full measure-weighted estimate can still
treat these neighborhoods; it remains to be proved.

## 4. Unchanged gate-by-gate decision

| Original gate | New evidence | Remaining original requirement | Decision |
|---|---|---|---|
| B08.2.2.1 | No new determinant calibration is needed | Already complete at the input | No duplicate credit |
| B08.2.2.2 | Full kinetic counts and exact comparison-coefficient representation | Adequate original physical determinant conditioning and complete responses on the actual tuning and trajectory domains | Remains partial |
| B08.3 | Background vacuum mass-zero counts | Actual original Ward roots or sufficient physical residuals at the required simultaneous coupling and cutoff data | Remains partial |
| B08.4 | Bounds can be evaluated on declared test mass families | One compatible interacting trajectory with the required additive tuning and original physical mass limit | Remains open |
| B08.5 | Complete physical current obstruction and fixed-gauge pole bound | Required critical-domain locality and full normalized sources, with physical soft-mass identification in the complete renormalized output | Remains partial |
| C14 and C18 | Sharper complete majorant structure and normalization criterion | Adequate physical normalized source bounds and the required cancellation through scale induction | Remain incomplete |

The original allowed physical residual route remains

\[
N\left|\frac{P(m_N,4\log N/K_0)}
{\widehat\delta(m_N,4\log N/K_0)}\right|\longrightarrow0.
\]

None of the five new proof notes supplies these masses, the required
conditioning on their domain, or the compatible interacting trajectory.
The review imposes no exact-root requirement, physical gap, arbitrary
larger mass strip, or additional continuum theorem beyond the original
acceptance. It also does not identify a small eigenvalue count or a
pointwise obstruction with the missing normalized source statement.

There is no newly completed necessary physical clause supporting a
subdivision for the requested hundredth. No criterion, weight or route
is revised by this review. Original B08 stays open; the native scores
remain 25 and 26. The historical Wilson score remains at theta zero;
general theta remains separately unassessed.

## 5. Verification and accounting

The four primary verifier programs declare exactly

\[
24+41+33+25=123
\]

grouped exact finite checks, all passing in the recorded independent
replays. The 4,096 source subsets, matrix row counts, trace-power pairs and
repeat replays are not added to that number. The fixed-gauge pole
corollary adds no finite-check count. Two additional, separately
attributed auxiliary Grassmann sign controls were executed during review;
they are recorded separately and are not included in the 123 primary
checks.

The all-gauge and arbitrary-period conclusions rest on their analytic
proofs and explicitly imported theorems. Finite checks do not prove those
uniform statements. Authorship overlap in the kernel classification and
thermal trace corollary is disclosed in the component reviews; the
distinct review of the trace corollary is supplied in section 1 above.

The exact resulting acceptance is

\[
\frac{1008}{25}+0=\frac{1008}{25}=40.32,
\qquad
\frac{4033}{100}-\frac{1008}{25}=\frac1{100}.
\]

The snapshot records the frozen scientific inputs to this decision.
Ledger preservation, immutable publication pins, the actual branch update
and repository validation must be checked on their resulting files and
commits; this scope review does not claim those future operations occurred.
