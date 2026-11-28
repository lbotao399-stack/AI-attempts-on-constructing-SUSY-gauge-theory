# Original all-plaquette control and complete massive-current transport

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Authors and reviewers: ChatGPT, GPT-6 Astra Pro, with separately
attributed tasks below. Issue149, task cliff40-15, original Wilson–Majorana
route; continuing pull request166.

**Requested threshold: 40.45. Established score: 2021/50=40.42.
This packet proves two new bounded results and adds zero score credit.**

Input commit: 015c166ec2a7d4a21ef26e006ceed4727db381cb.
Input tree: 565cc585c266bc62f23b5adbe92d8d154b983987.
The accepted map1.4.0, ledger, both assessments, original criteria,
earlier credit and every earlier proof remain unchanged.

## 1. Actual control of every rough plaquette

The [complete proof](plaquette_control/full_original_plaquette_control.md)
uses four successive positive-transfer inequalities. Their exponents
multiply exactly to
\[
\frac1N\frac1N\frac1N\frac1N=\frac1{N^4}.
\]
A single plaquette exponential changes its original shifted Wilson
weight exactly from coupling beta to beta-lambda. The first two
directions use positive modified Wilson convolutions; the transverse
directions use the complete positive scalar slice insertions. The
argument covers every original period, with no added even-period
restriction.

An auxiliary choice of antiperiodic spin signs in all four directions
permits all four transfer directions. In that comparison,
\[
0\le\left\langle
e^{(4/g^2)[1-\operatorname{tr}U_p/2]}
\right\rangle
\le
\left(\frac{m+8}{m+1}\right)^6e^4
\left[2\pi^2\max(1,24/g)^3\right]^4,\qquad m>-1.
\]
The original spin prescription and signed physical normalization are
then restored with explicit bounds. A transverse transfer direction
proves positivity of the single-plaquette marginal; positivity of the
entire signed spacetime measure is not assumed.

For the original roughness threshold,
\[
\max_p\|I-U_p\|>\frac1{311040},\qquad
2\left(\frac1{311040}\right)^2=\frac1{48372940800},
\]
the complete original absolute rough contribution tends to zero for
\[
g_N^2=\frac{K_0}{\log N},\qquad
0<K_0<\frac1{193491763200},\qquad
-\frac{K_0}{292559545958400\log N}\le m_N\le\frac1{2592}.
\]
Every original period with 3|N is covered. The negative-window
hypotheses hold eventually with explicit finite-regulator conditions
in the proof; the fixed-positive-mass bound holds at every period.

The main running factor is
\[
6\left(\frac{20735}{2591}\right)^6e^4(2\pi^2)^4
24^{12}K_0^{-6}(\log N)^6
N^{\,4-1/(48372940800K_0)}.
\]
Both additional errors, from the common-spin estimate and signed
normalization, are displayed in the proof. Every original source
coefficient remains. The full weighted norm also retains its entire
binomial factor; no smallness is claimed for the exponentially growing
source family at a fixed nonzero weight.

Authors: /root/collective_control_45 and /root.
The coordinator supplied the arbitrary-period four-axis argument and
the transverse marginal observation.
[Distinct analytic review](plaquette_control/reviews/independent_analytic_review.md):
/root/relative_tuning_45.

## 2. Complete rough-current transport at the exact bare-mass rate

The [second proof](relative_current/massive_rough_current_transport.md)
establishes the full original matrix bound
\[
\|D_W(m)^{-1}(t,0)\|
\le e\left(t+\frac1m\right)(1+m)^{-t},\qquad
m>0,\quad1\le t\le N/2.
\]
Every intermediate field remains in the inverse. The same complete
operator argument gives its first mass derivative. The source
calculation retains every clover row, all four spinor outputs, all
three cubic Wick pairings and both mass and coupling normalization
derivatives. The bound applies to the full two-independent-history
rough contribution in both
\[
c_1\tau_2-c_2\tau_1,\qquad s_2\tau_1-s_1\tau_2.
\]

At m=1/2592 choose once
\[
K_0=\frac1{1547934105600},\qquad
\frac1{48372940800K_0}=32.
\]
The rough probability then has the explicit factor
N^(-28)(log N)^6. After division by the complete bare-reference
squared scale, the entire two-history rough contribution is bounded
by the explicit expression in equation (19), with factor
\[
\frac{(\log N)^8}{N^{14}}\longrightarrow0.
\]
The exact prefactor, finite prefix, all individual readouts, cubic
defect and first source-response bounds are given in the proof.
This is a result at the displayed small fixed coefficient, not at K_0=1.

Author: /root.
[Distinct analytic and acceptance review](relative_current/reviews/analytic_and_scope_review.md):
/root/scope_45.

## 3. The actual remaining requirement

The original endpoint certificate permits an arbitrary common positive
change in signal magnitude. The new reference-scaled estimate does not
bound its error relative to the actual integrated signal. In particular,
\[
\frac{(\log N)^8}{N^{14}}e^{2N/\log N}\longrightarrow+\infty.
\]
This tests a possible loss of common scale; it is not a claim about the
actual decay rate or actual error.

No actual numerator sign, nonzero mixed Ward determinant or tuned mass
is inferred. The fixed negative endpoint is outside the shrinking
negative window. The original requirement remains
\[
|m_N|\le1/2592,\qquad
g_N^2=K_0/\log N,\qquad K_0>0\text{ fixed},
\]
\[
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]
Any independently prescribed coupling must be the same actual coupling
in these claims. In particular this packet does not prove the user's
displayed K_0=1 requirement. See the
[research and scope record](research_outcomes.md).

## 4. Exact verification and provenance

The two author programs declare 8+5=13 exact scientific groups,
with 613+147=760 internal assertions. The separately written
plaquette reviewer program adds four distinct groups:
\[
8+5+4=17.
\]
Repeated replays, source-hash checks and individual matrix entries
are not additional scientific groups. The companion's independent
finite hopping calculation retains all 972 Majorana coordinates
at period three. Neither program executes the full N=36 physical
integral. These are internal AI reviews and finite exact checks,
not external human refereeing or a proof-kernel certificate.

From the repository root:
~~~sh
python3 -I -B n1/research/cliff40_20261126/15/b08_relative_transport_20261128/plaquette_control/verify_full_original_plaquette_control.py
python3 -I -B n1/research/cliff40_20261126/15/b08_relative_transport_20261128/plaquette_control/reviews/verify_tilt_independent.py
python3 -I -B n1/research/cliff40_20261126/15/b08_relative_transport_20261128/relative_current/verify_massive_rough_current_transport.py
~~~

The [verification manifest](verification_manifest.json) pins the frozen
proofs, verifiers, certificates and separate reviews. The publication
record is added after observing the immutable remote commit and
its hosted workflow. The mathematical acceptance is
\[
\boxed{\frac{2021}{50}+0=40.42<40.45.}
\]

