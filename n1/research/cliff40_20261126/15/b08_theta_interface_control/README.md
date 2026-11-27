# Original determinant calibration and complete theta-interface sources

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro. Coordinator: /root.
Existing task: Issue 149 / cliff40-15, under Issues 104 and 15.
Actual scientific input: 9b4dac37de58729ce0734963ab47e287e1cfee33.

This packet proves a quantitative absolute lower anchor for the original
theta-zero Ward determinant and bounds every source coefficient of the
previously unbounded lattice theta interface. The two results have
different scopes. The determinant theorem supplies an absolute scale
on explicit-width candidate mass intervals. It does not locate an actual
tuned mass. The interface theorem controls the additional theta Ward
distribution without assuming that its Haar-null support makes it vanish.

All original gauge links, adjoint Majorana rows, spinor outputs, clover
leaves, source degrees, coincident contacts, cubic defect and thermal
signs are retained. Products of integrated amplitudes keep independent
complete gauge histories. There is no physical state truncation,
replacement of the finite-mass measure, or added physical mass-gap
assumption.

## 1. An explicit absolute original determinant scale

The [complete determinant proof](scope/absolute_original_determinant_anchor.md)
is authored by /root/b08_scope_35 and separately accepted in the
[analytic review](response/reviews/absolute_determinant_anchor_review.md)
by /root/theta_response. It uses
\[
 \beta\ge4,\quad 3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592.
\]
The hatted quantities retain the original unnormalized amplitudes,
so that
\[
 \widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1
 =Z_N^2(c_1\tau_2-c_2\tau_1).
\]
Its exact mass degree and leading coefficient satisfy
\[
\begin{aligned}
 \deg_m(\widehat c_1\widehat\tau_2-
                 \widehat c_2\widehat\tau_1)
 &=12N^4-2N/3-1,\\
 [m^{12N^4-2N/3-1}]
 (\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1)
 &\ge\frac{3072e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}}>0.
\end{aligned}
\]
The bracket means the coefficient of the displayed mass power. Full
Clifford contractions reduce this coefficient exactly to minus four
times the original magnetic clover coefficient integral at separation t
and electric clover coefficient integral at separation t minus one.
Their complete transfer expressions have opposite reflection signs.
Full Haar witnesses and a finite inverse moment give the displayed
quantitative margin. The proof retains the final temporal holonomy and
all charged and neutral gauge harmonics.

For every prescribed interval
\([m_-,m_+]\subset[-1/2592,1/2592]\) of positive width, a closed
subinterval has width at least
\[
 \frac{m_+-m_-}{2(12N^4-2N/3)}
\]
and throughout it
\[
\boxed{\begin{aligned}
 |c_1\tau_2-c_2\tau_1|\ge{}&
 \frac{3072e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}\\
 &\times
 \left(\frac{m_+-m_-}{4(12N^4-2N/3)}\right)^{12N^4-2N/3-1}.
\end{aligned}}
\]
Every polynomial root and multiplicity remains in the interval
argument. The factor involving \(8+1/2592\) comes from the original
physical partition upper bound, applied twice.

This holds on every prescribed running family
\(\beta_N=4\log N/K_0\) with a fixed \(K_0>0\), once \(\beta_N\ge4\).
The earlier exceptional-coupling condition is unnecessary. The bound
has its stated exponential and large-power losses; it does not assert
a power-law or cutoff-independent critical signal.

## 2. The charge interface is a finite measure

The [complete one-link proof](interface/full_link_theta_variation.md),
authored by /root/theta_lattice and separately
[reviewed](response/reviews/full_link_variation_review.md) by
/root/theta_response, uses the existing integer lattice charge Q.
For each original link and color direction, the full fundamental
diagnostic determinant has circle frequency at most four. Its circle
polynomial therefore has at most eight zeros counted with multiplicity,
unless it vanishes identically on that circle.

The proof includes identically singular fibers, multiple crossings,
and isolated assigned-zero values. Essential variation means variation
of the distributional function; a value assigned at a single point
does not create a spurious jump. The full sixteen-diagnostic charge
satisfies
\[
 \operatorname{Var}^{\mathrm{ess}}Q\le128.
\]
For the original left Haar derivative \(X_{e,a}\), with
\(T_a=-i\sigma_a/2\), the full circle convention gives
\(d/ds=-2X_{e,a}\). The resulting total-variation bound is
\[
\boxed{
 \bigl\|X_{e,a}e^{i\theta Q}\bigr\|_{\mathrm{TV}}
 \le\frac{64}{\pi}\left|\sin\frac{\theta}{2}\right|
 e^{(4N^4-1/2)|\operatorname{Im}\theta|}.}
\]
The norm denotes the total mass of the absolute-value measure. The
factor \(4\pi\), its sign in distributional pairing and the original
probability-Haar normalization are retained. The estimate vanishes
exactly at integer multiples of \(2\pi\).

The physical Wilson Pfaffian and every complementary source coefficient
also have link frequency at most four. Additional clover or gauge
factors keep their own degrees; this Gaussian degree bound is not
assigned to them without calculation.

## 3. Complete normalized source bounds

The [normalized interface theorem](response/normalized_theta_interface_sources.md)
is authored by /root/theta_response and separately accepted in the
[source review](interface/reviews/normalized_source_review.md)
by /root/theta_lattice. It includes the original interacting physical
weight and normalization.

For every original canonical source coefficient of degree \(2k\),
the normalized insertion of \(X_{e,a}e^{i\theta Q}\) has modulus at
most
\[
 40960\beta|\theta|e^{4N^4|\operatorname{Im}\theta|}
 \left(\frac{1+|m|}{1+m}\right)^{6N^4}
 \left(\frac{6N^4}{1+m}\right)^k
\]
on the explicitly stated full signed-cap joint domain. A second
version keeps the exact periodic sine factor.

On
\[
 -\frac1{12N^4}\le m\le\frac1{2592},
\]
the common mass, inverse-coupling and angle radii remain
\[
 \frac1{769N^4},\qquad\frac1{32768N^4},\qquad\frac1{16N^4}.
\]
For nonnegative mass and beta derivative orders p and q, and positive
theta derivative order r, the complete normalized interface coefficient
at the real base has derivative modulus at most
\[
 \boxed{
 20480\beta\,p!q!r!\,7^k769^p32768^q16^r
 N^{4(k+p+q+r-1)}.}
\]
For r equal to zero, all mass and beta derivatives at theta zero
vanish exactly. The normalization derivatives, every source position,
and fully saturated coefficients remain.

A smooth gauge spectator has its ordinary pointwise value on the
interface. For a merely measurable spectator, a specified representative
and pointwise bound on that measure are necessary. A Haar-essential
supremum cannot bound a measure supported on a Haar-null interface.
The full tangent, spinor contractions, gauge factors and link sums
retain their explicit costs when forming a summed Ward test.
Coefficientwise estimates do not by themselves sum the growing
hierarchy in a renormalized physical source norm.

The original
\(\tau=\theta/(2\pi)+4\pi i/g^2\) convention and the exact integer-charge
theta weight remain. The proof does not establish the interacting
continuum matching, all-theta positivity or a general-theta construction
score.

## 4. Acceptance boundary

The [work packet](WORK_PACKET.md) records the actual input and roles.
The canonical map-1.3 proposal splits only the previously uncredited
B08.2.2 tenth into absolute physical calibration of weight 1/50 and
remaining actual-domain conditioning of weight 4/50. All parent
acceptance statements, equivalent physical prescriptions, original
milestones and prior route records remain.

The [distinct scientific criterion review](reviews/absolute_anchor_scope_review.md)
addresses only whether this newly quantified physical calibration
meets the first leaf. The
[implementation review](reviews/absolute_anchor_implementation_review.md)
addresses exact accounting and guarded evidence application.
An old-evidence assessment under the refinement is still
\(403/10=40.3\); the subdivision adds zero points. Only an accepted
application of the new theorem at actual immutable proof/review pins
can add \(1/50\), giving \(1008/25=40.32\).

The authoritative current statuses are in the
[canonical assessment](../../../../milestones/assessment.json) and
[refinement record](../../../../milestones/B08_refinement_1_3.md).
This science packet and its pending candidate are preserved at their
actual publication pin before any subsequent accepted evidence
application. The theta-interface theorems receive no separate
historical theta-zero credit.

Still missing are the actual tuned-mass domain, sufficient conditioning
there, original physical residual control and a compatible interacting
trajectory with the necessary full-source locality. Original B08
remains open. A prescribed numerical target does not replace any
of these obligations.

## 5. Verification and attribution

| Component | Declared exact grouped checks | Separate replay |
|---|---:|---|
| Complete one-link interface fixtures | 13 | /root, read-only |
| Complete determinant-anchor fixtures | 46 | /root, read-only |
| Total finite scientific and provenance checks | 59 | passed |

The interface fixtures retain all sixteen full fundamental probes and
all 2048 physical source positions. The determinant fixtures retain
all 72 clover readouts, all 36 electric-current readouts, all four clover
leaves, all 4096 paths in their finite geometry and 45 complete Jensen
exponent pairs. These internal coverage counts are not added to the
declared total. The fixtures include explicitly labeled complete
auxiliary matrices and do not replace interacting Wilson dynamics.

The [interface verifier review](reviews/interface_verifier_review.md)
and [determinant verifier review](reviews/absolute_anchor_verifier_review.md)
pin the exact programs, certificates and actual read-only executions.
The accounting implementation has eight separately scoped regression
tests, including all 128 subsets of the seven unequal-weight B08 leaves
and byte-identical rendering of the three prior maps. These eight
software tests are not counted as scientific checks.

All analytic reviews are separately attributed internal AI reviews.
Dependencies and the source bytes checked at actual immutable commits
remain in the component source registries. The
[verification manifest](verification_manifest.json) records exact
file hashes, roles, executions and limits. No external human review,
formal proof verification, critical root, or continuum construction is
claimed by a passing finite program.
