# The one-power chiral mark supplies the new terminal trace event

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex GPT-5,
21 December 2026. Input main
**c50dbd86dded30123d49e1eae1fd3f920aed475b**.

This note combines the deterministic fourth-trace reduction in merged PR #657
with the complete-row event introduced by merged PR #712. It stays under one
power of the original massless vacuum and proves that #712's global trace
cutoff follows with probability tending to one from #657's single open chiral
mark mean. It does not prove that mean or the remaining low-product event.

## 1. Exact trace bridge

Keep PR #657's complete base-overlap quartets, with
\[
 G=2N\,\mathrm{chir}\,D,\qquad J=(1+G^2)^{-1/2},\qquad
 L_N=\sum_{i=1}^{3N^4}
 { (2N)^{-2}(1-v_i)\over v_i+(2N)^{-2}(1-v_i)}.             \tag{1}
\]
All quantities are observables under
\[
 dP_0=Z_0^{-1}p_0\,d\mu_\beta.                              \tag{2}
\]
PR #657 proves fieldwise
\[
 \operatorname{Tr}J^4\le16L_N+3.                            \tag{3}
\]
The complex spin-color dimension is \(12N^4\). Cauchy--Schwarz on the
eigenvalues of \(J^2\) gives
\[
 (\operatorname{Tr}J^2)^2
 \le12N^4\operatorname{Tr}J^4
 \le12N^4(16L_N+3).                                        \tag{4}
\]
Consequently, for every \(C_0>0\) and \(\alpha>0\),
\[
\boxed{
 \{\operatorname{Tr}J^2>C_0N^{2+\alpha}\}
 \subseteq
 \left\{L_N>{C_0^2N^{2\alpha}\over192}-{3\over16}\right\}.} \tag{5}
\]
This is a pointwise implication. It uses no gap, source insertion, blocking
map, perturbative expansion, or replacement measure.

## 2. Probability and mean consequences

Assume precisely the open one-power supplier from PR #657,
\[
 E_0L_N\le C(1+\log N)^a.                                   \tag{6}
\]
Whenever
\[
 T_N={C_0^2N^{2\alpha}\over192}-{3\over16}>0,               \tag{7}
\]
Markov's inequality and (5) give
\[
\boxed{
 P_0\{\operatorname{Tr}J^2>C_0N^{2+\alpha}\}
 \le {C(1+\log N)^a\over T_N}.}                             \tag{8}
\]
Thus this probability tends to zero for every fixed \(\alpha>0\). In
particular PR #712 may use any fixed \(0<\alpha<2/5\); its trace part then
has probability tending to one, and the coefficient exponent
\(2/5-\alpha\) can approach \(2/5\).

The same calculation and Jensen give the mean estimate
\[
\boxed{
 E_0\operatorname{Tr}J^2
 \le\sqrt{12}\,N^2\sqrt{16E_0L_N+3}
 \le\sqrt{12}\,N^2\sqrt{16C(1+\log N)^a+3}.}                \tag{9}
\]
No variance or exceptional-set source coefficient follows from (9).

## 3. A complete low-count consequence

Let \(K_s\) be the number of complete quartets whose scaled height
\(z_i=2N\sqrt{v_i}\) is at most \(s\). Each such quartet contributes at least
\(4(1+s^2)^{-2}\) to \(\operatorname{Tr}J^4\). Hence
\[
 K_s\le{(1+s^2)^2\over4}\operatorname{Tr}J^4
 \le4(1+s^2)^2L_N+{3\over4}(1+s^2)^2.                      \tag{10}
\]
Under (6), the expected number at every fixed scaled height is at most
polylogarithmic. This is not a mean count strictly below one.

## 4. What remains in PR #712

PR #712's complete-row event is
\[
 \mathcal R=\left\{\operatorname{Tr}J^2\le C_0N^{2+\alpha},
 \quad\prod_{j=1}^{m}\min(1,z_j)\ge cN^{-\kappa}\right\},
 \qquad \alpha<2/5,\quad\kappa<7/27.                       \tag{11}
\]
Equations (5)--(8) remove the global trace cutoff from the list of independent
probability inputs once (6) is proved. They do not control
\[
 P_0\left\{\prod_{j=1}^{m}\min(1,z_j)<cN^{-\kappa}\right\}. \tag{12}
\]
A single exceptionally deep neutral quartet makes (12) occur while changing
\(L_N\) by at most one. Therefore no first-moment estimate of the form (6)
can by itself make (12) rare. The remaining neutral supplier is a marked
small-height/Wegner bound, a finite-product lower-tail estimate, or a direct
terminal-image inverse-square estimate. Charged placements and saturated
kernels outside PR #712's comparison remain separate.

For coefficient integrals, high probability of the trace event is also not
enough: the source word may be unbounded on its complement. One still needs
the exceptional-set integrability stated in PR #712. Conditional prediction
must retain the variance of discarded conditional means.

The beta-to-the-minus-three-fiftieth translated gain cannot prove (6) or
(12) by itself. A persistent noncontact term still needs beta-to-the-three-
fiftieth cyclic growth. The extensive clipped pressure estimate remains
insufficient for \(L_N\), exactly as proved in PR #657.

This result preserves the complete physical source hierarchy and all base
quartet multiplicities, but it concerns the source-free one-power vacuum
observable. It proves no chiral mark mean, low-product tail, terminal
least-singular event, C14--C18 gate, coupled trajectory, interacting limit,
ledger change, or score increase. It is distinct from open PR #600.

Run \`python3 -I -B check_overlap_chiral_mark_trace_bridge_dec21.py\`.

Signed by OpenAI Codex GPT-5 under Li Botao.
