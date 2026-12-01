# Exact original Ward brackets and the refining-coupling interface

24 November 2026, America/Los_Angeles, project attribution.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
agent /root/quartic_full_space_review.
Task C14-wilson, own Issue 14 / PR80 continuation; Wilson–Majorana.
Issue 15 / PR75 retains the original mass-condition authorship and
ownership. Issue 104 is the separately owned receiving Ward-conditioning
interface; this packet supplies evidence to that interface.
Canonical criterion: commit 510b290145227725715cff8cd36b0842652beb48,
ledger blob 31fbb957081002731fb73ab039fc95714fb9db8d.
Bounded output: goal41_refining_ward/. No remote changes.
Separate mathematical review is required.

## 1. Result and unchanged physical condition

There are now executed rational interval certificates for the **original
PR75 condition**, with its full electric plus magnetic clover spectator,
local supercurrent, centered time difference and separation \(t=N/3\).
At \(N=48\) and \(N=96\), the complete compact weak-coupling limiting
coefficient has a unique simple Ward zero in the intervals below, all
inside \(|m|\le1/2592\). The full original compact integral therefore has
such a root at each of these fixed periods for all sufficiently small
positive couplings. An explicit sufficient coefficient error for
retaining that root is \(1/(100N^8)\), separately for each of the six
normalized coefficients and its first original mass derivative.

This is a fixed-period theorem and an explicit conditional error
interface. No coupling threshold along \(g_N^2=K_0/\log N\) is established.
In fact the existing original-source estimate proves that a direct
continuation of the \(N^{-4}\) windows with their nonzero canonical
source amplitudes fails on that running-coupling path.

The mass condition, notation and attribution are those of
[PR75, sections 1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md):
Claude Code, claude-fable-5-2, operated by Li Botao.
In particular,

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta},\qquad
g_N^2=\frac{K_0}{\log N},\qquad t=\frac N3 .
\tag{1}
\]

The complete original Ward identity retains its cubic gluino defect,
and a mass derivative retains its four- and six-gluino marked sources.
The present leading-coefficient calculation uses the exact two-field
amplitudes in (1); it does not replace the full identity or its induced
interactions by a quadratic action.

The ordered full-probe root theorem was already proved in
[PR81](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md),
blob 8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5. The new contributions here
are the executed original-prescription interval constants, the exact
full-period algebra check, and their quantitative perturbation interface.
PR53's fixed \(32^4,\ t=15\) magnetic-spectator point-split certificate is
a different observable and is not substituted into (1).

## 2. Complete finite-period coefficients

Use the original full-spinor formula (4) of PR81. Its \(X_{AB}\) is the
color-traced curvature covariance; \(Y\) is the full thermal Wilson
inverse. Thus the common normalization used by the certificate is

\[
\lim_{g\downarrow0}\frac{(s_i,\tau_i,c_i)}{12g^2},
\tag{2}
\]

where the factor twelve is the four-dimensional spin trace times the
three original adjoint colors. The same factor cancels from (1).
The complete compact weak-coupling limit includes the original
harmonic curvature residue. It is not a calculation in which that
residue has been removed.

For the spatial momentum, use \(a_j,w,u,E_{\rm g},E_{\rm f},d_q,F(t)\)
of [the exact temporal-kernel derivation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/separated_ward_refinement.md):

\[
\begin{aligned}
a_j=1-\cos q_j,\quad w=\sum_{j=1}^3a_j,\quad u=1+m+w,\\
&\cosh E_{\rm g}=1+w,\quad
\cosh E_{\rm f}=\frac{u^2+1+\sum_{j=1}^3\sin^2q_j}{2u},
\quad d_q=u-\cosh E_{\rm f},\\
&F(t)=\frac{\sinh((N/2-t)E_{\rm f})}
 {2u\sinh E_{\rm f}\cosh(NE_{\rm f}/2)},\qquad
\partial_0^cF(t)=-\frac{\cosh((N/2-t)E_{\rm f})}
 {2u\cosh(NE_{\rm f}/2)} .
\end{aligned}
\tag{3}
\]

The removable \(E_{\rm f}=0\) value is \((N-2t)/(4u)\).
These expressions sum every antiperiodic temporal frequency. At a
nonzero spatial momentum, the two diagonal curvature sums, with the
three-color trace divided out, are exactly

\[
\begin{aligned}
\frac13\sum_{1\le i<j\le3}X_{(ij),(ij)}(t,q)
={}&
\left[\sum_{1\le i<j\le3}
 2(a_i+a_j)(1-a_i/2)(1-a_j/2)\right]
\frac{\cosh((N/2-t)E_{\rm g})}
 {2\sinh E_{\rm g}\sinh(NE_{\rm g}/2)},\\
\frac13\sum_{i=1}^3X_{(0i),(0i)}(t,q)
={}&
\left[-(3-w/2)\sinh^2E_{\rm g}
 +\frac{2+w}{2}\sum_{i=1}^3\sin^2q_i\right]
\frac{\cosh((N/2-t)E_{\rm g})}
 {2\sinh E_{\rm g}\sinh(NE_{\rm g}/2)} .
\end{aligned}
\tag{4}
\]

The electric formula is valid away from the temporal contact support
of its Laurent numerator. Every occurrence in the executed periods
satisfies this requirement: \(t=N/3\), \(N\ge24\), including both
neighbors used by the centered current. The separate exact check at
\(N=12,t=4\) also satisfies it.

For completeness, the electric numerator before evaluating its
temporal transform is

\[
(3-w/2)\sin^2q_0+
\frac{1+\cos q_0}{2}\sum_{i=1}^3\sin^2q_i .
\tag{5}
\]

Consequently its transform is a finite combination of the full
periodic time kernel at \(t,t\pm1,t\pm2\). This gives (4) by the exact
kernel recurrence. The electric-magnetic crossed traces are the
centered time derivative of the magnetic sum in (4).

The following list gives all six per-spatial-mode contributions to
(2), before the common factor \(N^{-3}\) and the sum over all spatial
momenta. In these formulas the diagonal sums range over all indicated
original planes. A time derivative acts on the entire following
parenthesis; \(d_q\) is independent of time.

\[
\begin{aligned}
s_1:\;&-\partial_0^c\left[
 \frac13\sum_{A\ {\rm all\ six\ planes}}X_{AA}\,
 \partial_0^cF\right],\\
\tau_1:\;&\partial_0^c\left[
 \frac13\sum_{i=1}^3X_{(0i),(0i)}\,\partial_0^cF
 -\partial_0^c\left(\frac13\sum_{1\le i<j\le3}X_{(ij),(ij)}\right)F
 \right],\\
c_1:\;&\frac13\sum_{A\ {\rm all\ six\ planes}}X_{AA}\,d_qF,\\
s_2:\;&\partial_0^c\left[
 \left(\frac13\sum_{1\le i<j\le3}X_{(ij),(ij)}
       -\frac13\sum_{i=1}^3X_{(0i),(0i)}\right)d_qF\right],\\
\tau_2:\;&\partial_0^c\left[
 \frac13\sum_{i=1}^3X_{(0i),(0i)}\,d_qF\right],\\
c_2:\;&-
 \left(\frac13\sum_{1\le i<j\le3}X_{(ij),(ij)}
       -\frac13\sum_{i=1}^3X_{(0i),(0i)}\right)\partial_0^cF
 -2\partial_0^c\left(\frac13\sum_{1\le i<j\le3}X_{(ij),(ij)}\right)F .
\end{aligned}
\tag{6}
\]

Equation (6) follows by the complete Clifford trace in PR81 (4),
with source blade \(-\gamma_i\gamma_j\), sink \(S_0,T_0,\chi\), and
both original traces. The exact checker evaluates all 1,080 Clifford
words and verifies the resulting polynomial identities before any
momentum evaluation. In particular, both complete identities
\(S_0+2T_0=\gamma_0\chi\) are preserved in the two traces.

### The complete zero spatial momentum

At separated time the nonconstant temporal electric frequencies
contribute \(-3/N\) after summing the three electric planes and
dividing the color trace by three. The original harmonic covariance
adds \(1/N\) to that sum. The magnetic sum is \(1/N\). Therefore

\[
\frac13\sum_{1\le i<j\le3}X_{(ij),(ij)}=\frac1N,\qquad
\frac13\sum_{i=1}^3X_{(0i),(0i)}=-\frac2N .
\tag{7}
\]

In the column order \(s,\tau,c\), the full contribution before
\(N^{-3}\) is

\[
\begin{pmatrix}
\sinh^2E_{\rm f}F/N&-2\sinh^2E_{\rm f}F/N&-d_0F/N\\
3d_0\partial_0^cF/N&-2d_0\partial_0^cF/N&-3\partial_0^cF/N
\end{pmatrix}.
\tag{8}
\]

At \(m=0\), (8) contributes \(3/(2N^4)\) to the normalized \(c_2\).
The harmonic electric and magnetic contributions alone cancel in
that entry; the nonconstant temporal electric contribution does not.
This distinction is necessary to reproduce the original full-probe
coefficient of PR81.

At the actual \(t=N/3\), including \(m=0\), the code uses the exact
rational expression

\[
F(t)=\frac{u^t\sum_{j=0}^{t/2-1}u^{2j}}{1+u^N},\qquad
\partial_0^cF(t)=-\frac{u^t+u^{2t}}{2u(1+u^N)}
\quad(q=0).
\tag{9}
\]

Thus there is no division by a vanishing hyperbolic sine.

## 3. Executed exact brackets

All numbers in this table are strict outward bounds. The last two
columns use the original bare-mass derivative and the determinant
of the normalized entries (2).

| \(N,t\) | Bracket for \(N^4m\) | \(\partial_m\mathfrak m\) on the entire bracket | \(N^9\lim_{g\downarrow0}\delta/(12g^2)^2\) |
|---|---|---|---|
| \(24,8\) | \((-958,-954)\) | \((1.020271795676,\ 1.023714547761)\) | \((64.736007432359,\ 64.838154224799)\) |
| \(48,16\) | \((-813,-809)\) | \((1.005250772957,\ 1.006015486009)\) | \((55.949875803390,\ 55.970812431286)\) |
| \(96,32\) | \((-781,-777)\) | \((1.001315835496,\ 1.001499286444)\) | \((54.004658396410,\ 54.009585179559)\) |

The \(N=24\) bracket lies outside the imported \(|m|\le1/2592\)
compact-limit window. It is an algebraic certificate for the full
displayed limiting formula; no extension of the source theorem's mass
domain is inferred from it. The \(N=48\) and \(N=96\) brackets lie
entirely inside that window and can invoke the fixed-period compact
limit.

Every interval operation uses integer numerators with common
denominator \(2^{192}\), with outward rounding. Machin's rational
arctangent identity and an explicit rational Taylor remainder enclose
all trigonometric inputs. All temporal sums use the exact periodic and
antiperiodic images. The spatial signed-permutation orbits have their
full integer multiplicities; these sum to \(N^3\). No momentum tail is
discarded. Each of the six mass derivatives is propagated through
the entire formula.

The separate checker uses the complete \(N=12,t=4\) formula at
\(m=-1/2592,0,1/2592\). Its spatial cosines lie in
\(\mathbb Q(\sqrt3)\); its time kernels are finite Chebyshev
polynomials, evaluated without square roots or infinite series.
It takes the actual centered difference of the undifferenced
currents and the full Laurent numerator (5). Every final coefficient
and derivative is rational after the complete spatial sum.
All thirty-six rational results lie in the independent image-kernel
intervals. Their full integers are saved losslessly in hexadecimal
in original_ward_formula_certificate.json.

### An explicit interacting stability input

On either admitted bracket, suppose each of the six actual
coefficients divided by \(12g^2\), and each of its first mass
derivatives, differs from its complete compact weak-coupling limit
by at most

\[
\frac1{100N^8}.
\tag{10}
\]

Then the original interacting Ward determinant is positive throughout
the bracket, the original Ward mass has opposite signs at its two
endpoints, and its derivative is greater than \(1/2\) throughout.
It follows that there is exactly one simple original Ward root there.

This is proved by interval inclusion: enlarge each of the six value
intervals and each derivative interval by (10), and evaluate the
original quotient (1) and its full derivative. These enlargements
allow independent errors, so correlated physical errors satisfying
(10) are included. The enlarged derivative intervals are respectively

\[
\begin{array}{c|c}
N&\partial_m\mathfrak m\\ \hline
48&(1.005250755568,\ 1.006015503408)\\
96&(1.001315833445,\ 1.001499288496)
\end{array}
\tag{11}
\]

and the enlarged endpoint intervals still have the required strict
signs. The certificates retain all enlarged determinant and endpoint
bounds. Compact \(C^1\) convergence from PR81 supplies (10) for all
sufficiently small \(g>0\) at each of these two fixed periods.
That qualitative convergence does not provide a numerical value
of the required coupling threshold.

## 4. The refinement limit and the actual missing estimate

PR81 already proves the ordered full-probe formula, with its
\(W_\rho,L_x,\beta_\chi\) and \(\rho=1/3\):

\[
\lim_{N\to\infty}\lim_{g\downarrow0}
 N^4\mathfrak m(\zeta/N^4,g)=\zeta+\beta_\chi
\quad\hbox{with one derivative},\qquad
\beta_\chi=
\frac{48\sum_x L_xW_{1/3}(x)}
 {18+48\sum_xW_{1/3}(x)}>0 .
\tag{12}
\]

The three finite certificates do not by themselves prove (12), a
coupling-uniform estimate, or an interacting continuum limit.

The quantitative central-chart calculation in
[PR53, simultaneous_signed_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/simultaneous_signed_ward.md)
has coefficient-majorant dependence

\[
\frac{\exp(CN^4\log N)}{\sqrt{\log(1/g)}}.
\tag{13}
\]

Its stated simultaneous domain is \(g\le\exp[-\exp(N^5)]\);
its stated observable is the point-split magnetic-probe condition.
Neither that domain nor its observable is silently replaced here.
The proof's majorant concerns full two-clover polynomial minors and
their mass derivatives; adding the finitely many electric leaves
and centered-current terms of (6) leaves the same functional
dependence, with a changed finite constant. Even if that extension
is used, the scalar requirement that this majorant be no greater
than (10) is

\[
\log(1/g)\ \ge\
10^4N^{16}\exp(2CN^4\log N).
\tag{14}
\]

Equation (14) is only arithmetic on that sufficient majorant, not
a necessity for the actual physical coefficients. It is not a new
extension of the domain in which (13) was proved. On the required
logarithmic path,

\[
\log(1/g_N)=\frac12\log\!\left(\frac{\log N}{K_0}\right),
\tag{15}
\]

so (14) cannot hold for all sufficiently large \(N\). The source
domain \(g_N\le\exp[-\exp(N^5)]\) would itself require

\[
K_0\le\log N\,\exp[-2\exp(N^5)],
\tag{16}
\]

whose right side tends to zero. Choosing couplings arbitrarily faster
than the prescribed running is not a solution of the original RC
trajectory problem. The
[complete source hierarchy on that simultaneous sequence](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/simultaneous_free_hierarchy.md)
already proves a central gauge and massless Gaussian limit there.

### A physical-source obstruction to this particular continuation

There is also an actual source estimate, stronger than failure of
the majorant (13). PR81 section 4 gives, on its explicit good-event
domain,

\[
|c_i|,|s_i|,|\tau_i|
\le
\frac{C(1+\eta N^{3/2})}
 {b(1-\eta)(1-2\eta)}
\exp[-d_t\log(1+b/4)],
\tag{17}
\]

where the source already defines
\[
u=\frac{g^2}{146279772979200},\quad
b=m+u,\quad
\eta=N^4\exp\!\left[-\frac1{1016064\,u^2}\right],\quad
d_t=\min(t-1,N-t-1).
\]

Fix a bounded \(N^4m\) interval and \(K_0>0\). At
\(g_N^2=K_0/\log N\), for all sufficiently large admitted periods,
\[
b\ge\frac{K_0}{2\cdot146279772979200\,\log N},\quad
\eta N^{3/2}\le\frac14,\quad d_t\ge\frac N4,\quad 0<b\le1 .
\]
Since \(\log(1+b/4)\ge b/5\), (17) gives
\[
\frac{N^4|c_2|}{12g_N^2}
\le
\frac{5C\cdot146279772979200}{9K_0^2}
N^4(\log N)^2
\exp\!\left[-\frac{K_0N}
 {40\cdot146279772979200\,\log N}\right]
\longrightarrow0 .
\tag{18}
\]

The original full-probe ordered limit on the same bounded
\(N^4m\) intervals is
\[
\lim_{N\to\infty}\lim_{g\downarrow0}
\frac{N^4c_2}{12g^2}
=\frac32+4\sum_x W_{1/3}(x)>\frac32 .
\tag{19}
\]

A direct finite-period lower bound strengthens this comparison.
Its formulation was suggested during the separate review by
GPT-6 Astra Pro agent /root/quartic_reference_review; the author
independently checked the factorization and inequalities below.
The separately attributed
[logarithmic-running result](review/log_running_incompatibility.md)
has its own review by the coordinating agent.
Take even \(N\) divisible by three, \(t=N/3\), and
\(-M/N^4\le m\le0\), with \(N^3\ge M\), \(N\ge12\), and
\(N^4\ge2592M\) so that the entire interval is in the imported
compact-limit mass domain.
The electric coefficient in (4) factors exactly as
\[
-(w+2)\sum_{i=1}^3(1-a_i/2)\sum_{\substack{j=1\\j\ne i}}^3a_j
\ \le\ 0.
\tag{19a}
\]
The magnetic coefficient is nonnegative. Since \(F>0\),
\(\partial_0^cF<0\) and the centered derivative of the positive
periodic kernel is negative at this separation, every nonzero
spatial-momentum summand of \(c_2\) in (6) is nonnegative.
For (8), Bernoulli's inequality gives
\[
u^t+u^{2t}\ge2-\frac{M}{N^3},\qquad
1+u^{3t}\le2,\qquad \frac1u\ge1.
\]
Hence the full leading coefficient obeys the explicit bound
\[
\lim_{g\downarrow0}\frac{c_2}{12g^2}
\ \ge\
\frac{3}{4N^4}\left(2-\frac{M}{N^3}\right)
\ \ge\ \frac{3}{4N^4}.
\tag{19b}
\]
By (18), the actual logarithmic-running coefficient has modulus at
most \(3/(8N^4)\) for all sufficiently large admitted periods,
uniformly on this same shallow mass interval. Its distance from
the leading coefficient is therefore at least \(3/(8N^4)\), and
the ratio of this lower bound to (10) is exactly
\[
\frac{3/(8N^4)}{1/(100N^8)}=\frac{75}{2}N^4 .
\tag{19c}
\]
A continuation satisfying (10) on these near-zero mass windows is
therefore incompatible with the actual logarithmic-running source
bound. This is a failure of the specified continuation hypothesis.

This conclusion does not exclude a correctly displaced interacting
Ward root. The same source proof gives the necessary one-sided
location, for a polynomially visible covered channel,
\[
m_N\le
-\frac{K_0}{146279772979200\,\log N}
+C_{a,p,1/3}\frac{\log N}{N}.
\tag{20}
\]
It calls for control of the original condition around a negatively
shifted mass center, including the complete marked residual and
the actual Ward determinant there.

## 5. What newer source theorems supply

The mass windows must be compared using each theorem's actual
hypotheses.

* Both \(N=48,96\) intervals lie in the original fixed
  \(|m|\le1/2592\) window and in the all-compact first-block gap
  window \(|m|\le1/216\). The latter is
  [PR73's unrestricted cell bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/gap/all_compact_cell_gap.md),
  blob ff291e441416672ec4dea1d42301fc8ae18b6c9c:
  \(\operatorname{Re}(D_W(m)+Q^\dagger Q)\ge m+1/108\).
* Neither interval lies entirely in the older signed-flat
  \(|m|\le1/(54N^2)\) window of the
  [original signed-reference theorem, section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886a879ad7a07f7212bc5e38cd73ebfa63436216/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/signed_reference_kernel_normalization.md).
  These are arithmetic mass-interval comparisons, not assertions
  that the additional coupling, scalar-reference or conditional
  normalization hypotheses have been verified here. The older
  restriction is not reimposed on
  later estimates whose own theorems have a larger domain.
* The newer
  [original Wilson normalization theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/510b290145227725715cff8cd36b0842652beb48/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md)
  proves
  \[
  Z_m\ge(1+m)^{6N^4}Z_{\rm gauge}>0\quad(m>-1).
  \]
  Its complete original-source bound retains the factor
  \((m+8)^{6N^4-k}/(1+m)^{6N^4}\).
  Its bare-mass continuity bound has \(9^{6N^4-k}\) in the numerator.
  These are valid absolute bounds, including joint spacetime gauge
  spectators and every source degree. They do not provide a lower
  bound for \(\delta\) or a small relative derivative.
* The canonical
  [local mass-source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md)
  and
  [spatial quadratic-source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/516545e0043bc70a6a720ed11916fa3a50a08417/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md)
  estimates control their stated transfer-operator budgets. Their
  full-source and contact scope is retained. Neither an upper
  operator bound nor normalizer positivity supplies the needed
  relative Ward estimate.

The exact
[complete residual identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/510b290145227725715cff8cd36b0842652beb48/n1/research/stage45_curved_20261124/mass/ward_residual_and_conditioning.md)
already isolates that estimate: the absolute value of the entire
mass-marked residual numerator in its equation (4) must be bounded
by \(\theta|\delta|\), with \(\theta<1\), on an admitted physical
mass interval. All cubic-defect contributions, mass contacts and
opposite reference compensators remain in that numerator.
This packet does not prove that estimate.

The native axial-symmetry clause of B08 concerns the full native
renormalized local output. No native source estimate is transferred
to the Wilson condition (1), and no Wilson result here completes that
separate clause. No assumption of C16 is made.

## 6. Reproduction and scientific status

Commands actually executed from the workspace parent:

~~~sh
python goal41_refining_ward/certify_original_ward.py --period 24 --lower -958 --upper -954 --output goal41_refining_ward/original_ward_N24_certificate.json
python goal41_refining_ward/certify_original_ward.py --period 48 --lower -813 --upper -809 --output goal41_refining_ward/original_ward_N48_certificate.json
python goal41_refining_ward/certify_original_ward.py --period 96 --lower -781 --upper -777 --output goal41_refining_ward/original_ward_N96_certificate.json
python goal41_refining_ward/verify_original_ward_formula.py
~~~

The interval certificates contain the complete six value and derivative
enclosures, endpoint signs, positive determinant bounds, perturbation
checks, original field counts and mass-domain checks. The independent
algebra replay retains complete exact rational values and derivatives.

Proved here: finite original-prescription limiting brackets, strict
responses and an explicit conditional coefficient budget. Imported:
the fixed-period compact \(C^1\) limit, the ordered refinement theorem
and the original-source restriction (17). Not executed: any interacting
compact gauge integral or running-coupling root. Not proved: a
renormalized physical mass center, the complete relative residual
bound, or preservation of that center through the interacting
renormalization construction. B08 remains open; no point is awarded.
