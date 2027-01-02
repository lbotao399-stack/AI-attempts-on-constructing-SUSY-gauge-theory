# Exact all-depth relative physical noise-seed law

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint-overlap U04/U16/U17. Input `0aaaa2bcfc610ded9eafad8036c438bb4ea571a0`. Li Botao, operator; OpenAI Dot, 2 January 2027. This establishes the actual pure-noise seed price relative to the positive microscopic same-plus pair, not the complete mixed source producer.

## 1. Actual normalized forward law, before any outcome conditioning

Work at fixed finite depth on the actual period, with the A numbers retained on P as [Pair (1)–(3)](../mass_gap_20261227/gap_twisted_pair_dec27.md). The microscopic weight is either the original nonnegative vacuum weight or the nonnegative ordered centered same-plus pair weight. One can multiply it by any nonnegative microscopic test, or use any nonnegative test of the positive pair-position measure (with the original physical source coefficient and compensation retained). Denote the resulting finite positive measure by \(\nu\), without normalizing its total. The subsequent auxiliary probability does not depend on which of these microscopic measures was used.

Use precisely [November §7.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), pp. 37–38, and [Readings (1)](overlap_occupied_readings_dec24.md). At each forward step, conditional on the fine input and on the actual predictor choices and shared pre-noise tags, the product coarse-link probability is

\[
 \prod_{b\in E'} Z_{\Lambda_s}^{-1}\exp[-\Lambda_s s(V_b Q_b^{-1})]dV_b,
 \quad \Lambda_s=\kappa\beta_{s+1},\quad
 Z_a=\int_{SU(2)}e^{-a s(H)}dH.
\]

Here \(E'\) is the actual stored positive coarse-bond set (one representative per physical noise bond), \(s=1-\tfrac12\operatorname{ReTr}\), and the law is real. \(Q_b\) is the actual selected predictor, not an independent sampled link nor a deterministic flat predictor. Inversion, seams and auxiliary frames are isometries; they do not create additional representatives. Set \(H_{s,b}=V_bQ_b^{-1}\). Conditional Haar right-translation proves that the entire vector \((H_{s,b})_b\) has the product law \(\pi_{\Lambda_s}^{\otimes E'}\), with \(d\pi_a=Z_a^{-1}e^{-a s}dH\), independent of the fine input and of the pre-noise tags. All subsequent choices and repairs retain their original conditional probability laws. In particular integrating a later normalization does not multiply the original microscopic coefficient by any new scalar. Iterate the conditional identity in forward chronological order, or successively integrate in reverse order when testing a deterministic roster. For any finite deterministic roster \(\mathcal R\) of DISTINCT physical representatives over arbitrary steps, any bounded Borel nonnegative functions \(F_{s,b}\), and any such \(\nu\),

\[
 \boxed{\int \prod_{(s,b)\in\mathcal R}F_{s,b}(H_{s,b})\,d\widehat\nu
 =\nu(1)\prod_{(s,b)\in\mathcal R}\pi_{\Lambda_s}(F_{s,b}).}
 \tag{1}
\]

Here \(\widehat\nu\) extends the actual original finite measure by the complete auxiliary history. The product of all \(H_{s,b}\) is therefore independent of the microscopic measure's test and is a product over all levels even though the \(V_b\)'s, predictors, repairs, and clipped columns are not independent. No independence of protected Gaussian coordinates or of signed Fock coefficients is asserted. In particular no conditioning on a later repair outcome, a terminal chart, or the absence of other large fields is allowed in (1). This identity is valid without a positive lower bound on \(\nu(1)\), and remains an equality if it is zero.

## 2. Explicit SU(2) radial bound, valid also at small real stiffness

For eigenvalues \(e^{\pm i\theta}\), set \(q=s(H)=1-\cos\theta\). With the fundamental chord \(r(H)=\|1-H\|\) we have \(r^2=2q\). Normalized Haar gives
\[
 d\mu(q)=\tfrac2\pi\sqrt{q(2-q)}\,dq,\qquad 0\le q\le2.
\]
Indeed the radial Haar density is \((2/\pi)\sin^2\theta\,d\theta\) and \(dq=\sin\theta\,d\theta\). For \(a\ge1\),
\[
 Z_a\ge\tfrac{4}{3\pi e}a^{-3/2},\qquad
 Z_{a/2}\le\tfrac{8}{\pi}\Gamma(3/2)a^{-3/2};
\]
the lower is obtained by integrating \(0\le q\le1/a\), and the upper by replacing \(\sqrt{2-q}\) by \(\sqrt2\) and integrating to infinity. For \(0\le a\le1\), \(Z_{a/2}/Z_a=\mathbb E_{\pi_a}e^{a q/2}\le e\). Thus the universal \(C_*=3e\sqrt\pi\) bounds this ratio on the entire real half-line. The actual pure-noise chord tail and its weighted variant are
\[
 \begin{split}
 \pi_a(r\ge d)&\le C_* e^{-a d^2/4},\\
 \pi_a(e^{c q}\mathbf1_{r\ge d})&\le C_* e^{-a d^2/8}
 \quad(0\le c\le a/4).
 \end{split}\tag{2}
\]
The second uses the additional tilt \(a q/4\) on the event, with total tilt at most \(a/2\). If \(d>2\) the event is empty. With the exact same representatives, (1) applies simultaneously to every prescribed list of such weights and thresholds. Repeated reads of one representative must first combine their weights into one \(c\) and the largest threshold; they do not give another tail factor.

In [Components §1](overlap_occupied_components_dec24.md), \(y=x+\ell\), \(g=y^{-1/2}\), \(S_y=\exp((\log\log y)^2)\), \(t=gS_y\). The noise-large factor of November (10.10) is supported on \(r(H_{s,b})\ge W_0t\), is between zero and one, and is bounded by the event in (2). The original real running band gives \(\beta_{s+1}\ge y/2\). Hence for \(m\) prescribed distinct noise-large representatives at possibly distinct levels the exact integrated relative bound is
\[
 \int \prod \text{noise-large factors}\,d\widehat\nu
 \le \nu(1) C_*^m\exp[-(\kappa W_0^2/8)\sum_{(s,b)} S_{y_s}^2].
 \tag{3}
\]
The weighted version with \(c\le\Lambda_s/4\) pays half that rate. No scalar compensation, selection of new fields, or independent prefactors are inserted. For a deterministic finite support with \(v\) candidate noise representatives, the count of large representatives has elementary independent Bernoulli generating-function majorant \(\prod(1+p_{s,b}(e^u-1))\) for \(u\ge0\), \(p_{s,b}\le\min(1,C_*e^{-\Lambda_s d_{s,b}^2/4})\). One can thus sum the pure-noise possibilities on an actual fixed support without treating dependent repair flags as independent.

## 3. Predictable selections and exact scope

The same reserve can be used for a roster chosen before the current noise vector, with choices allowed to depend on all preceding levels and on the actual pre-noise predictor labels at this one. At a step let \(R_s\subset E'\) be such a predictable set, with predictable thresholds and tilts. Define the step factor to be the product over \(R_s\) of
\[
 C_*^{-1}\exp(\Lambda_s d^2/8) e^{c s(H)}\mathbf1_{r(H)\ge d}
\]
for the weighted case (or use exponent \(\Lambda_s d^2/4\) for no tilt). Conditional expectation is at most one by the actual conditional product law. The running product is therefore a nonnegative supermartingale on the extended finite probability space, conditional on every microscopic configuration; the normalization of intermediate choice/tag laws also preserves the supermartingale. At a bounded stopping step the same expectation is at most one by elementary backward induction, including empty selection. Multiply by any original positive microscopic measure \(\nu\) and integrate to get its relative version. This is an exponential reserve for predictable selected noise events, not an assertion that an outcome-dependent count of chosen seeds has a product probability. The latter must be estimated by a deterministic union/majorant (or by a genuinely predictable exploration revealing previously undisclosed noise).

The unweighted exact relative inequality (3) is available in the original positive pair law independently of a vacuum lower bound or spectral gap, before expanding in signed occupied words. It is a concrete paid subtype: **physical forward-noise-only large events on a fixed roster, with remaining history integrated**. It does not furnish the actual microscopic fine-curvature seed price relative to that pair. The predictor chord inequality November (10.5) traces output curvature to both noise and inherited fine curvature, with \(C_J L^{-2}\) times a sum of fine plaquette chords; it does not give a contracting sup bound (the sum may contain order \(L^4\) plaquettes). Nor does (3) bound signed marked derivative arrays, where the weights depend on the same present or later noise, or compare clipped B to a raw column under a postselected intact history. These require the actual mixed-source cap or a separate positive relative estimate of the weighted curvature/repair law. No U1 score claim.

## 4. Relative pure-noise reserve on the fixed terminal magnetic chart

The restriction about postselection in §1 concerns product equality, not a comparison with an independently proved positive minorization. In the same fixed P chart used for the separated pair, the [native terminal relative denominator (1)](overlap_native_terminal_relative_denominator_jan02.md) gives, for a bounded nonnegative test \(F\) of a fixed roster \(S\) of terminal links with positive Haar mass,
\[
 c_F\nu(1)\le\widehat\nu(F)\le C_F\nu(1),\quad
 C_F=Z_{\Lambda_0}^{-|S|}\operatorname{Haar}(F),\quad
 c_F=e^{-2\Lambda_0|S|}C_F.
\]
The actual last stiffness is \(\Lambda_0=\kappa\beta_1\), bounded at the fixed starting scale uniformly in finer depth and retained larger A period. In particular \(c_F\) has a strictly positive uniform lower bound there, since \(Z_{\Lambda_0}\le1\). For any nonnegative all-depth noise-only product \(A\) with relative bound \(\widehat\nu(A)\le p_A\nu(1)\) from (1)–(3), including the predictable reserve at its bounded stopping step, positivity implies
\[
 \frac{\widehat\nu(FA)}{\widehat\nu(F)}
 \le \frac{\|F\|_\infty}{c_F}p_A .
\]
If \(A\) is measurable before the final noise (or reads only pre-noise history and nonselected last links), the sharper terminal (1) applied to \(A\) gives \(\widehat\nu(FA)/\widehat\nu(F)\le e^{2\Lambda_0|S|}p_A\). Unbounded nonnegative tilted products follow by monotone convergence. These quotients are asserted only when the denominator is positive. The single fixed chart cost suffices for the relative pure-noise price on the actual terminal magnetic patch; it is not a product independence statement on a conditioned terminal chart, a bound on arbitrary later repair tags, or a proof that the chart pair itself has a uniform positive normalized lower bound.
