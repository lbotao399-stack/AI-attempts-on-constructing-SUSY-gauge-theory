# R164: finite transient source joining suffices for the first H4 band

D06 Issue #300 and evidence PR #303, original Wilson–Majorana; human
Renko6626, native Dot source_join164. Exact input
092be37df94c2c3f7bfec78738516e8c7c595ac2, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Preserve even equal all-AP,
strict inner mass, \(\beta=4\log N\), and \(a\asymp N^{-1/2}\).
Inputs: R162 shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0
§§3–4 (uniform comparator source CDF and chart-averaged form domination);
R163 stationary_heat_coupling163.md 66fa4f8fd3ef5d7091be1ed9d452d1306928e549
§3 (source invoice and physical price); and ordinary \(\mu_*\) heat option
smooth_representative_heat163.md de6791cd3480e801ab16c83f3c9f67351a3a2f61.
No Codex, new route or source replacement by fiat.

**Result.** A common-mask coupling need not reach a jointly invariant
law, or verify source overlap at every time. For the same source
invoice as R163 it suffices to control source overlap at **one transient
terminal joining** reachable by \(M=\lceil a^{-8/9}\rceil\) exact marginal
updates from an arbitrary joining of the stationary *marginal* laws.
A second variant uses Cesàro source overlap and needs only a horizon
\(M\gtrsim a^{-4/5-\varkappa}\), any fixed \(\varkappa>0\).
These are rigorous weakenings of the joining construction, not a
construction of a source-accurate transient coupling.

## 1. Setup and one-terminal-time estimate

For each fixed R162 chart, use its genuine trimmed Wilson and Maxwell
averaged mask transitions \(P_W,P_G\), preserving their respective
positive measures, with self-adjoint spectrum in \([0,1]\).
Write \(A=I-P_W,\ B=I-P_G\) and \(\mathcal E_W(u)=\langle u,Au\rangle\).
Let \(X_0,Y_0\) have any joint law with *these marginal laws*. Realize
a paired \(M\)-step path for which, conditional on the full joint
past \(\mathscr H_j\) up to the current pair, the next marginal
transitions are \(P_W(X_j,\cdot), P_G(Y_j,\cdot)\).
Neither time-homogeneity nor joint stationarity/reversibility is
required. Synchronizing a freshly selected genuine mask, then
coupling the conditional draws, is permitted but not required.
This is **co-adapted** exact marginals; a pair of individually
stationary time series with hidden access to the other's future is
not enough. Every one-time marginal stays stationary; each marginal
also obeys the genuine own multi-step transition. Set
\(T_j u(y)=\mathbb E[u(X_j)\mid Y_j=y]\), a contraction between the
same Hilbert spaces for all j, with inner product antilinear in the
first entry.

For any possibly complex square-integrable \(v=v(Y)\), repeated
conditional expectation yields
\[
 \mathbb E[\overline{v(Y_M)}u(X_0)]
   =\mathbb E[\overline{(P_G^Mv)(Y_0)}u(X_0)]
   =\langle P_G^M v,T_0u\rangle.
\]
An exact separate identity gives
\[
 \|u(X_M)-u(X_0)\|_2^2
   =2\langle u,(I-P_W^M)u\rangle\le 2M\mathcal E_W(u).
\]
Here the equality uses both stationary marginals and the reversible
own transition; \(1-x^M\le M(1-x)\) on \([0,1]\).
By adding \(u(X_M)-u(X_0)\) to the paired test and Cauchy–Schwarz,
\[
 |\langle v,T_M u\rangle|
 \le \|P_G^Mv\|\|u\|+\|v\|\sqrt{2M\mathcal E_W(u)}. \tag{1}
\]
No correlation comparison or joint mismatch has been assumed for
any step.

For the literal flat source mode \(v=q_{G,\gamma}\), use
\(\nu_v([0,r])\le C L(\sqrt r+1/N)\) from the R162 first-resolvent bound
(with \(L\) polynomial in \(\beta\)). The total source norm has
the same \(CL\) cap. Since \((1-\lambda)^{2M}\le e^{-2M\lambda}\)
on its \([0,1]\) spectrum and
\(e^{-2M\lambda}=\int_{\lambda}^\infty 2M e^{-2M r}\,dr\),
Tonelli with the CDF bound (also bounding \(r\ge1\) by the total mass)
gives
\[
 \|P_G^M v\|\le C\sqrt L(M^{-1/4}+N^{-1/2}). \tag{2}
\]
The possible comparator kernel stays in the \(N^{-1/2}\) term.

## 2. Physical budget and exact remaining supplier

Average (1) over actual R162 charts, using their norm-preserving
read maps and Jensen followed by
\(\mathbb E_\gamma\mathcal E_{\gamma,W}(u)\le\mathcal E_{\rm dense}(u)\).
The stationary mismatch assumption (4) of R163 can be replaced
by its literal **terminal** counterpart:
\[
 |\langle q_W,u\rangle-
       \mathbb E_\gamma\langle q_{G,\gamma},T_{\gamma,M}u\rangle|
 \le L'\sqrt{\mathcal E_{\rm dense}(u)}+\varepsilon_N\|u\|. \tag{3}
\]
It in fact suffices to verify (3) on true dense slow tests only,
not a uniform map energy estimate on all tests. \(q_W\) is the
centered, normalized real Wilson–Majorana \(q_{\rm poly}\) mode
(and complex notation for its Fourier transform), not a scalar
moment of a fitted conditional law. Take a unit test in the genuine
\([0,\delta]\) window \(\delta=a^{4/3}\). For
\(M=\lceil a^{-8/9}\rceil\),
\(M^{-1/4}+\sqrt{M\delta}=O(a^{2/9})\). The forward terminal overlap
contributes at most \(C\sqrt L(a^{2/9}+N^{-1/2})\); this is distinct
from the actual source mismatch \(\varepsilon_N+L'\sqrt\delta\).
The squared physical first-band price \(a^{-2}K^8\) times the first
term is \(O(a^{2/45}\operatorname{poly}\beta)\), because
\(2(2/9)-2/5=2/45>0\).
The source mismatch still needs the total
\(\varepsilon_N=o(a^{1/5})\) or a sufficient signed alternative.
The useful range of polynomial transient horizons lies strictly
between \(a^{-4/5}\) and \(a^{-14/15}\) in exponent, with fixed power
margins using (1). The horizon is a coupling design parameter,
not the full R157 physical heat time; the prior R160 signed-contact
bookkeeping remains unchanged.

## 3. Shorter, averaged source option

For completeness average the pre-step laws
\(\bar T=M^{-1}\sum_{j=0}^{M-1}T_j\). The exact two-step expansion
of R163 with unequal one-time joint laws gives a new boundary:
\[
 \frac1M\sum_{j=0}^{M-1}\mathbb E[
 \overline{v(Y_{j+1})-v(Y_j)}(u(X_{j+1})-u(X_j))]
   =\langle v,[B\bar T+\bar T A+(T_M-T_0)/M]u\rangle.
\]
Its absolute value is at most \(2\sqrt{\mathcal E_G(v)\mathcal E_W(u)}\)
by marginal squared increments. The boundary costs at most
\(2\|u\|\|v\|/M\). Repeat the R163 differentiating-semigroups proof with
a comparator band \(b\le B<2b\), including 1 at the top. Its pairing
with \(\bar T u\) costs
\(2\sqrt2 b^{-1/2}\|v\|\sqrt{\mathcal E_W(u)}
+2(Mb)^{-1}\|v\|\|u\|\).
For \(d=\max(\delta,1/M)\), bound the band below d by contraction,
and sum higher dyadic bands against the R162 source mass. The
additional boundary sum is at most
\[
 C\sqrt L M^{-1}(d^{-3/4}+N^{-1/2}d^{-1})\|u\|
 \le C\sqrt L(d^{1/4}+N^{-1/2})\|u\|.
\]
Thus the averaged comparator overlap on a unit dense \(\delta\)-slow test
is \(O(\sqrt L[d^{1/4}+N^{-1/2}])\) after averaging charts. A strict
fixed power margin \(M\gtrsim a^{-4/5-\varkappa}\) pays the first band,
provided the **average** source mismatch, (3) with \(T_M\) changed
to \(\bar T\), meets its same budget. No existence of a limiting
joint invariant law or permanence of alignment is needed.
For fixed β or logs alone the physical power cannot be paid by this
generic bound.

The two variants impose different source conditions: one terminal
check at an optimizable fixed horizon, or an average over a shorter
horizon. Starting from a perfectly source-coupled one-time law is
not enough unless either transient compatibility is proved. Using
independent chains trivially satisfies exact marginal dynamics but
need not align the sources. No lower bound on actual original q,
proof of complete source mismatch, signed H4 closure, or G entry
is claimed.

Exact companion replay verifies 408 co-adapted finite trajectories,
including a genuinely joint nonstationary time-inhomogeneous example,
both endpoint and averaging identities, and scale arithmetic.
The small Lean artifact checks six finite algebraic and scale
statements, not the analytic kernel or continuum estimates.
