# Independent oriented-center investigation after PR 218

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: PR 218, commit `c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`,
tree `352b70b2cac5afa684992af3afd65d48dc84ab47`.

**The requested 40.45 is not established.** The reviewed score remains
`1011/25=40.44`; this packet requests zero completion credit. It proves
a full positive-mass temporal winding comparison and calculates why
its absolute error budget does not yet bound the error relative to the
original separated-current signal. No actual mixed signed center,
same-mass physical determinant exclusion, or tuned family is obtained.

The packet is on the independent branch
`work/149-oriented-mass-20261129`, stacked on
`work/149-joint-response-20261129`. PR 217 and PR 166 work are not
modified or imported as new scientific premises. The ledger, rubric,
assessments and obstruction register remain byte-identical to the input.

## 1. Exact question retained

The required domain and original prescription are unchanged:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad\beta_N=4\log N.
\]

The [input joint enclosure][joint] already proves the complete
electric/electric cancellation and the remaining identity

\[
s_2\tau_1-s_1\tau_2
=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2.
\]

Its surviving electric/magnetic covariance retains a signed center.
The unfiltered determinant probe is still
`gamma_0[chi]-(c_1/c_2)[chi]`. Products of integrated amplitudes keep
two independent thermal histories; no reconstruction multiplier or
gauge integration is shared between them. The input enclosure is used
as an error budget, not as a value or sign of that center.

## 2. Complete spatial resummation and temporal winding

The [temporal comparison](coarse/positive_mass_temporal_winding.md)
inverts the entire time-diagonal spatial Wilson block first. Its
Hermitian part is bounded below by `(1+m)I`, and the complete temporal
hopping operator has norm one. For `m>0` the resulting operator series
converges without truncating a spatial mode, a spinor output, a source
term or a gauge field. It gives

\[
\left\|(D_W(m)^{-1})_{t,0}\right\|
\le\frac1{m(1+m)^{\min(t,N-t)}}.
\]

Periodic and antiperiodic in the following formulas label the two
temporal fermion boundary conditions. The physical theory remains
antiperiodic. Closed paths that distinguish these boundary conditions
require at least `N` temporal hops. With the original Pfaffian
orientation and all `12N^4` fermion coordinates,

\[
\boxed{
\left|\log
\frac{\left.\operatorname{Pf}(CD_W(m))\right|_{\rm antiperiodic}}
     {\left.\operatorname{Pf}(CD_W(m))\right|_{\rm periodic}}
\right|
\le12N^4\sum_{k=N}^{\infty}\frac{(1+m)^{-k}}k
\le\frac{12N^3}{m(1+m)^{N-1}}.}
\]

For a fermionic seam on the longer arc between the original source
slices, the full separated covariance obeys

\[
\boxed{
\left\|
\left.(D_W(m)^{-1})_{t,0}\right|_{\rm antiperiodic}
-\left.(D_W(m)^{-1})_{t,0}\right|_{\rm periodic}
\right\|
\le\frac2{m(1+m)^{N-t}}.}
\]

The proof calculates the exact additional offsets for centered
currents, the coarse `+3,-3` placements, and both complete cubic Ward
sources. It retains every Wick pairing and both Pfaffian and partition
responses. The complete connected mass and coupling derivatives are
estimated directly from the convergent operator series and the
original source integral; no upper bound is differentiated as an
identity. The extra current-normalization contacts remain in the
original quotient.

For the actual fully integrated two-history Ward numerator, the same
calculation gives

\[
\begin{aligned}
&\left|\left.(s_2\tau_1-s_1\tau_2)\right|_{\rm antiperiodic}
-\left.(s_2\tau_1-s_1\tau_2)\right|_{\rm periodic}\right|\\
&\quad\le\frac{331776N^3}{m^2}
\left\{\frac4{(1+m)^{N-2}}
+\frac{\exp[48N^3/(m(1+m)^{N-1})]-1}{(1+m)^{2t-2}}\right\}.
\end{aligned}
\]

The corresponding determinant comparison has the same prefactor and
replaces the powers `N-2,2t-2` by `N-1,2t-1`. These are explicit
absolute error bounds for the original integrated quantities. Neither
signed comparison center has been evaluated.

At the positive admissible endpoint the log-Pfaffian budget is exactly

\[
31104N^3\left(\frac{2592}{2593}\right)^{N-1}\longrightarrow0.
\]

These bounds hold uniformly in the gauge field and at every positive
coupling, hence at the actual `beta_N=4 log N`. They are uniform
asymptotic statements at each fixed positive mass. They provide no
uniform extension through zero to negative masses. The periodic
comparison still contains the complete Wilson breaking source.

## 3. Exact failure of the available relative conversion

The [independent comparison](acceptance/current_relative_comparison.md)
uses the input's available explicit lower anchor

\[
c_2(t;m,4\log N)\ge
\frac{\exp[-(2240N-6800+6\log2)N^3]}
{N^3(4\log N)^{64(N-3)N^3}}.
\]

Using the actual complete current row norms, the direct covariance
part of the absolute boundary error is bounded above by

\[
\frac{1152N^{3/2}}{m(1+m)^{2N/3}}.
\]

Dividing this error budget by the displayed lower anchor produces

\[
\begin{aligned}
\frac{1152N^{9/2}}m\exp\Big[&(2240N-6800+6\log2)N^3\\
&+64(N-3)N^3\log(4\log N)-\tfrac{2N}{3}\log(1+m)\Big]\\
&>2985984N^{9/2}\exp(2051N^4),
\qquad 0<m\le1/2592.
\end{aligned}
\]

This is a lower bound on the **computed upper budget**, not on the
actual error. It proves that these particular bounds cannot certify
the needed small relative error. It does not preclude a sharper
correlated estimate. The full normalized Pfaffian reweighting term is
also retained in the comparison note.

## 4. Spatial parity leaves the signed mixed term present

The [exact parity calculation](orientation/spatial_parity_nonelimination.md)
uses the Majorana-preserving spatial reflection

\[
\lambda(x_0,\mathbf x)\longmapsto
i\gamma_0\lambda(x_0,-\mathbf x),\qquad
(i\gamma_0)^TC(i\gamma_0)=C,\qquad\det(i\gamma_0)=1.
\]

Every original clover leaf is transported. The electric curvature
changes sign and the magnetic curvature does not; the full current
spinors nevertheless both transform by the same `i gamma_0` matrix.
Both original mixed scalar readouts are parity even. This checks an
actual symmetry of the complete original law, including the cubic
source, oriented measure and connected normalization contacts.
It rules out a parity-based deletion of the interference term; it
does not assign that term a value or sign.

## 5. Acceptance and remaining calculation

The new results do not discharge any open acceptance leaf. An actual
same-mass certificate is still needed for

\[
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0,
\qquad |m_N|\le1/2592,\qquad g_N^2=1/\log N.
\]

The [already known density of regular masses at fixed coupling][regularity] does
not establish coexistence with the small Ward residual. The remaining
task is to evaluate or enclose the signed electric/magnetic center
and the original determinant at the same admissible mass, with error
strictly smaller than the corresponding signed signal, and then
supply the required regulator-family argument. An alternative remains
an actual nonzero-determinant residual certificate with
`N |mathfrak m_N| -> 0`, or another proof satisfying the original
existence criterion. Separately oriented centers are a sufficient
route, not a new mandatory acceptance condition. No physical `N=36`
integral is evaluated in this packet.

Verification on the frozen source proofs passed `5+6+3=14` exact
method groups: complete temporal/Pfaffian/source checks, the parity
calculation, and the relative-budget arithmetic. Source-byte checks
are counted separately. The temporal matrix fixture is the complete
`3 x 1 x 1 x 1` lattice at `m=1/2`, outside the physical mass cap;
it is explicitly a method check.

The proof authors and distinct internal AI reviewers are identified
in the work packet and review files. Finite exact checks validate
only their stated algebra, source support and arithmetic. They are
not physical integral evaluations, external human reviews or formal
proof-system certificates. The acceptance report records zero new
completion credit. Verification commands and frozen byte identities
are recorded in the packet manifest.

[joint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8b274878f901690f7f3a9e6861bcdaba3c1fdf3/n1/research/cliff40_20261126/15/b08_joint_response_20261129/physical/full_signed_current_enclosure.md
[regularity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8b274878f901690f7f3a9e6861bcdaba3c1fdf3/n1/research/cliff40_20261126/15/b08_fixed_coupling_mass_20261129/regularity/fixed_coupling_regular_mass_research.md
