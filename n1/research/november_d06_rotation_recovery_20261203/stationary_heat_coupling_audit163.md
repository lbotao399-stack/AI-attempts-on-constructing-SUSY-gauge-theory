# Independent internal AI review: stationary coupled heat for D06 (R163)

Human operator Renko6626; independent native ChatGPT reviewer
`/root/stationary_review163`; no Codex or external human review. D06 Issue
#300, evidence PR #303; original Wilson–Majorana only. Input
`3fc82f91f059173cc1fcc51cd60450feedb2cc88`, shared chart R162
`f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0`. Reviewed the operator
argument independently of a proof of any Wilson–Maxwell coupling.

**Decision:** accept the conditional comparison below. It replaces a
required form-transfer bound by stationary joint source control, not by
existence of an arbitrary stationary joining.

## Innovation identity without joint reversibility

Let \((X,Y),(X',Y')\) have the same joint law \(\kappa\), with actual
and Gaussian marginal laws at the named chart. Require conditional
*averaged* marginal transitions given the whole pair to be \(P_W(X)\)
and \(P_G(Y)\), respectively. These are averages of orthogonal conditional
projections, so \(A_W=I-P_W,\ A_G=I-P_G\) are self-adjoint positive
contractions. For real tests \(u,v\), set \(Tu=\mathbb E[u(X)\mid Y]\).
The two equal-time pairings both equal \(\langle v,Tu\rangle\) by
stationarity. The two mixed-time pairings are
\(\langle v,TP_Wu\rangle\) and \(\langle P_Gv,Tu\rangle\).
Accordingly
\[
 \langle v,(A_G T+T A_W)u\rangle
  =\mathbb E[(u(X')-u(X))(v(Y')-v(Y))].
\]
Pointwise marginal transitions are important; merely requiring the
correct marginal path laws does not justify the mixed-time equalities.
Each marginal squared increment equals twice its own energy. Therefore
the right side has absolute value at most
\(2\sqrt{\mathcal E_G(v)\mathcal E_W(u)}\). Complex momentum follows
with conjugation of the \(v\) increment and the corresponding Hermitian
inner product. Neither joint reversibility, commutation nor existence of a
density for \(\kappa\) appears.

## Band overlap and physical accounting

For \(v\) supported at \(b\le\lambda\le \min(2b,1)\) in \(A_G\),
differentiate \(\langle e^{-tA_G}v,T e^{-tA_W}u\rangle\).
The derivative is minus the above innovation pairing evaluated on the
two heat-evolved tests. Its magnitude is bounded by
\(2\sqrt{2b}\,e^{-bt}\|v\|\sqrt{\mathcal E_W(u)}\). The terminal pairing
vanishes because \(b>0\), and thus the unevolved pairing is bounded by
\(2\sqrt2\,b^{-1/2}\|v\|\sqrt{\mathcal E_W(u)}\).

The R162 regularized *first* inverse implies the Gaussian source spectral
distribution bound at every positive \(b\le1\): the scalar inequality
\(1_{[0,b]}(\lambda)\le 2b/(\lambda+b)\) gives
\(\|1_{[0,b]}(A_G)q_G\|^2\le K_\beta(\sqrt b+1/N)\).
This does not move a spectral projector across a noncommuting form
inequality. The second-chaos premise in R162 is valid for the specified
literal comparator source; the coupling argument itself may use arbitrary
\(L^2\) tests. Put \([0,\delta)\) in the contraction piece (including any
exact zero modes). Partition the rest into disjoint half-open dyadic bands
starting at \(\delta\), closing the last at \(1\). Summing
\[
 b^{-1/2}\|1_{[b,2b]}(A_G)q_G\|
 \le C\sqrt{K_\beta}(b^{-1/4}+N^{-1/2}b^{-1/2})
\]
over these bands gives the geometric sums with first terms
\(\delta^{-1/4}\) and \(N^{-1/2}\delta^{-1/2}\). Consequently
\[
 |\langle q_G,Tu\rangle|
 \le C\sqrt{K_\beta}(\delta^{1/4}+N^{-1/2})
       (\|u\|+\delta^{-1/2}\sqrt{\mathcal E_W(u)}).
\]
This is a source-specific transfer estimate, not a general energy estimate
for \(Tu\). All constants are uniform in the chart when the R162 statement
is. Pull tests back to the common actual marginal and average over charts;
Cauchy–Schwarz (or Jensen) bounds the mean square root of the trimmed
actual energy by the square root of its chart average, which is dominated
by the original actual form. Averaging does not require comparing spectra
of heat operators in different charts. For an original slow test
\(\delta=a^{4/3}\), the right side is
\(O(\sqrt{K_\beta}(a^{1/3}+N^{-1/2})\|u\|)\).
Any unfiltered source mismatch assumption of the form
\(L_\beta\sqrt{\mathcal E_W(u)}+\varepsilon_N\|u\|\) contributes
\(L_\beta a^{2/3}+\varepsilon_N\) on original slow unit tests.
Squaring and multiplying by \(a^{-2/5}\) pays all displayed powers
with polynomial-log constants, including the leading \(a^{4/15}\)
term. The condition on the residual is
\(\varepsilon_N=o(a^{1/5})\) if this symbol already includes all
prefactors; an external polynomial-log factor needs its own margin.

## Scope and existence

The product joining, with independent actual/Gaussian updates, is a
stationary admissible joining, but gives \(Tu=0\) for centered \(u\) and
does not provide neutral source agreement. Even with a common random
mask, a product joining is stationary for each mask because each fixed
conditional refresh preserves its own law. A general proposal to
stationarize a source-aligned coupling by empirical-time averaging
would need tightness, kernel continuity or a substitute passing
invariance to a limit, and a uniformly maintained source defect
estimate. None follows just from an aligned initial coupling. The signed
angular residual, source agreement for a useful joint stationary law,
common physical trajectory, and full covariance acceptance remain open.

## Audited general cutoff form consequence

By Hilbert duality the band bound gives
\(\|1_{[b,2b)}(A_G)Tu\|\le 2\sqrt2\,b^{-1/2}\sqrt{\mathcal E_W(u)}\),
with the last band closed at \(1\). Its contribution to
\(\mathcal E_G(Tu)\) is at most \(2b\) times the squared norm, hence
\(16\mathcal E_W(u)\). Below \(b_0\) the contribution is at most
\(b_0\|u\|^2\) by contraction. For \(0<b_0\le1\), the number of high
bands is at most \(1+\lceil\log_2(1/b_0)\rceil\), including a possible
last singleton. Thus
\[
 \mathcal E_G(Tu)\le b_0\|u\|^2+
 16(1+\lceil\log_2(1/b_0)\rceil)\mathcal E_W(u).
\]
If \(\mathcal E_W(u)=0\), let \(b_0\downarrow0\) to obtain
\(Tu\in\ker A_G\). This is a general **cutoff** form bound; it does not
give an unregularized linear form bound with constant independent of
the cutoff. Chart averaging uses the R162 actual form domination, so
\(b_0=a^{4/3}=o(a^{4/5})\) pays the R162 additive form allowance, and
the logarithmic multiplier is \(O(\log N)\). This still requires source
agreement for the same joining. The direct dyadic source estimate
above does not need the additional logarithmic form multiplier.
