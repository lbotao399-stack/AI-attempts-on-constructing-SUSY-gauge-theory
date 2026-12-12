# R163: stationary heat-bath pair comparison for the neutral slow source

D06 Issue #300, PR #303. Human operator Renko6626; ChatGPT GPT-6 Astra
native root; signed independent internal AI audit in
[stationary_heat_coupling_audit163.md](stationary_heat_coupling_audit163.md).
Original Wilson–Majorana only. Input PR head
`3fc82f91f059173cc1fcc51cd60450feedb2cc88`, frozen acceptance
`496b64b7c802cf87e13431a8b22630ea45a352a2`. This is a proved
operator reduction, conditional on a still-unpaid **actual source mismatch**,
not an actual source coupling or a D06 closure.

## 1. An exact two-chain identity

For one R162 chart \(\gamma\), let \(P_W,P_G\) be the two **averaged
trimmed-mask** heat-bath transitions, reversible contractions in the actual
clipped positive Wilson–Majorana law and the free comparator law. Set
\(A=I-P_W,\ B=I-P_G\). Their spectra lie in \([0,1]\), and write
\(\mathcal E_W(u)=\langle u,Au\rangle,\ \mathcal E_G(v)=\langle v,Bv\rangle\).
Keep the selected mass and all four period slots as in R162; the comparator
may fix the periods or take the same independent period convention as R162.

Let \((X,Y),(X',Y')\) be two successive paired steps with the **same**
one-time joint law \(\kappa\). Conditional on \((X,Y)\), suppose the
marginal laws of \(X'\) and \(Y'\) are \(P_W(X,\cdot)\) and
\(P_G(Y,\cdot)\), respectively. No equality of the two exteriors and no
joint detailed balance is assumed. Define \(T u=\mathbb E_\kappa[u(X)\mid Y]\).
For complex tests the pairing is antilinear in the first argument. Expanding
the four products gives
\[
 \mathbb E_\kappa [\overline{v(Y')-v(Y)}(u(X')-u(X))]
   =\langle v,(BT+TA)u\rangle .
\]
Both endpoint terms use stationarity of the pair, the crossed terms use the
two conditional marginal transitions, and the \(Y\) term uses its own
reversibility. For each marginal, the squared increment mean is twice
the respective form. Thus
\[
 |\langle v,(BT+TA)u\rangle|
 \le 2\sqrt{\mathcal E_G(v)\mathcal E_W(u)}. \tag{1}
\]
It would be incorrect to set \(BT=TA\) here. The rational four-state
fixture in the accompanying exact replay is jointly stationary and
nonreversible, has different nonzero marginal eigenvalues \(1/2,1\), and
has nonzero cross pairing \(1/2\).

For any \(v\) with \(B\)-spectrum in \([b,2b)\) (last band includes 1),
put \(v_t=e^{-tB}v,\ u_t=e^{-tA}u\). The derivative of
\(\langle v_t,T u_t\rangle\) is the negative of the left pairing in (1),
applied to the vectors at time \(t\). The pairing tends to zero because
\(\|T\|\le1\) and \(b>0\). Integrate the derivative using
\[
 \sqrt{\mathcal E_G(v_t)}\le \sqrt{2b}\,e^{-bt}\|v\|,\qquad
 \sqrt{\mathcal E_W(u_t)}\le\sqrt{\mathcal E_W(u)}.
\]
This gives, for arbitrary \(u\),
\[
 |\langle v,Tu\rangle|
 \le 2\sqrt2\,b^{-1/2}\|v\|\sqrt{\mathcal E_W(u)}. \tag{2}
\]
We used only bounded self-adjoint marginal losses; exact transport of
three conditional subspaces, or a bound on a comparator form of \(Tu\),
is not needed.

For completeness, (2) also supplies a general (source-independent) cutoff
form bound. By Hilbert duality applied to the whole band,
\(\|\mathbf 1_{[b,2b)}(B)Tu\|\le 2\sqrt2 b^{-1/2}\sqrt{\mathcal E_W(u)}\).
Multiplication by its upper spectral endpoint \(2b\) bounds the band's
energy by \(16\mathcal E_W(u)\). The bottom spectrum below \(d\) contributes
at most \(d\|u\|^2\), including zero. By orthogonality,
\[
 \mathcal E_G(Tu)\le d\|u\|^2+
   16[1+\lceil\log_2(1/d)\rceil]\,\mathcal E_W(u),\qquad 0<d\le1.
\]
This also implies \(Tu\in\ker B\) for \(u\in\ker A\), by letting \(d\)
decrease to zero. Choosing \(d=a^{4/3}\) after averaging charts gives a
valid instance of the old R162 cutoff form invoice: an \(O(\log(1/a))\)
relative factor and an additive \(a^{4/3}\) norm-square factor, both
within the physical budget. This conclusion uses only stationarity and
the pointwise marginal transitions; it does not supply source alignment.

## 2. Sum the source-weighted Maxwell spectrum, not the total spectrum

In R162's fixed chart apply the regularized **first-resolvent** bound in
[shared_tree_masks162.md](shared_tree_masks162.md) to the actual literal flat
quadratic source \(q_{G,\gamma}\). Let \(L\) be a nonnegative fixed power
of \((1+\beta)\) with a uniform constant. Since
\(\mathbf1_{[0,r]}(\lambda)\le2r/(\lambda+r)\) for \(\lambda\ge0\),
\[
 \|\mathbf1_{[0,r]}(B)q_{G,\gamma}\|^2
 \le C L(\sqrt r+N^{-1}),\qquad 0<r\le 1.
\]
Changes by constant factors at the last band are immaterial. This bound
uses the second-chaos spectral measure of \(q_G\), **not** reversibility of
the pair, and includes a possible chart-specific kernel. The band below
\(d\in(0,1]\) is bounded by the same norm times \(\|u\|\). For bands
\(b=2^k d\), apply (2); their sum is bounded by
\[
 C\sqrt L\sqrt{\mathcal E_{W,\gamma}(u)}
 \sum_{k\ge0}[(2^kd)^{-1/4}+N^{-1/2}(2^kd)^{-1/2}].
\]
The sum is geometric, not a volume count. Thus
\[
 |\langle q_{G,\gamma},T_\gamma u\rangle|
 \le C\sqrt L(d^{1/4}+N^{-1/2})
        (\|u\|+d^{-1/2}\sqrt{\mathcal E_{W,\gamma}(u)}). \tag{3}
\]
Uniformly average the chart bounds and use Jensen plus the R162 exact
tower/form domination
\(\mathbb E_\gamma \mathcal E_{W,\gamma}(u)\le\mathcal E_{\rm dense}(u)\).
Here \(u\) is one actual test pulled to each chart, not the eigenfunction
of a different operator in each chart. No differentiation of the
trimmed operators or interchange between the heat of different charts
is used.

## 3. The missing actual supplier is now a source-projected stationary joining

Let \(q_W\) be one of the true centered normalized \(q_{\rm poly}\)
source modes in the R157/R160 first angular band. It suffices to construct,
for these same charts, paired steps as in Section 1 such that
\[
 |\langle q_W,u\rangle -
       \mathbb E_\gamma\langle q_{G,\gamma},T_\gamma u\rangle|
 \le L'\sqrt{\mathcal E_{\rm dense}(u)}+\varepsilon_N\|u\|. \tag{4}
\]
\(L'\) may be polynomial in \(\beta\). Here \(\varepsilon_N\) denotes the
total residual including any growing prefactor, not merely a bare power.
This condition is only a linear source test, not strong \(L^2\) agreement
of complete field configurations. At \(d=a^{4/3}\) choose \(u\) in the
genuine dense slow band; after duality (3)–(4) give a retained amplitude
\(O(\sqrt L(d^{1/4}+N^{-1/2})+L'\sqrt d+\varepsilon_N)\).
Square and multiply by the R157 price \(a^{-2}K^8 =
a^{-2/5}\beta^{-8(1/30+\eta)}\), using \(N^{-1/2}\asymp a\).
The first three squared terms have positive powers \(4/15,8/5,14/15\).
The remaining term vanishes for \(\varepsilon_N=o(a^{1/5})\) even without
using the favorable displayed logarithm. This removes R162's separate
\(\xi_N\) form-leakage target **if** (4) is supplied. The actual
remaining \(W_b(-\mathcal A_t+\mathcal I_0)\) is not estimated here.
No conclusion for another band, the mass trajectory, the complete
signed hierarchy, D10, or Spin(4).

A product joining always exists and usually contributes zero for centered
\(q_G\); it proves nothing about (4). One can also start with any prescribed
joining and construct a synchronized common-mask **Markov coupling**:
couple the two conditional draws for the selected mask, with each marginal
kept exact. When the chosen kernel is Feller, finite-dimensional tightness
from the fixed marginal laws gives a stationary subsequential Cesàro
limit. This alone also need not preserve the source overlap. The independent
conditional draws are Feller in the compact tree-group and affine Gaussian
coordinates (continuous positive clipped density on compact actual fibers;
Gaussian conditional means linear on their exterior supports), so existence
of an invariant joining is not itself the missing theorem.

The useful test for a nontrivial coupling construction is consequently
survival of the projected estimate (4) after stationarization. One can use
a coupling with independently tracked exteriors; exact deterministic
transport of all matched exterior sigma-fields is not required. In
particular the fixed-chart no-go in the companion audit is not a no-go
for this approach. R161–R162 exclude inferring (4) from uniform small raw
chart coordinates or from independent single-face repair.

## Reproduction and limits

Run `python3 -I -B verify_stationary_coupling163.py` for the exact
four-state witness and 81 increment-pair checks. Strict Lean 4.36 finite
rational checks are in `StationaryCoupling163.lean`; the analytic Hilbert,
stationary-kernel, source-mismatch and continuum mathematics is not formalized
by that file.

