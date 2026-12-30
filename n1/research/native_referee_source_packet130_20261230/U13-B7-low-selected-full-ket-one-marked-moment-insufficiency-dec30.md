# Existing one-marked positive bounds do not imply full-ket low deletion
Dec 30 22:53 UTC. Algebraic counterexample to an inference, not a counterexample to the original physical Wilson gauge theory. It respects quaternionic chirality-preserving directional overlap identities and the known abstract same-law bounds. Its artificial spectral law is not claimed to arise from the original compact gauge measure.

Let one plus and one minus Kramers pair form the four-dimensional input. Put
\[
 K=k\begin{pmatrix}0&I_2\\-I_2&0\end{pmatrix},\quad
 D=(I+K)^{-1},\quad c=(1+k^2)^{-1/2}.
\]
Then K is anti-Hermitian, flips chirality and commutes with the real quaternionic spinJ. The half-normalized overlap identity holds: D†+D=2D†D and D†D=c² I. Use C=diag(−J_2,+J_2) and the fixed normalized Pf(C) orientation (or add an inert spin block so complete original permutation sign is positive). The massless vacuum coefficient is p0=c². The centered skew matrix K C^-1 has two skew singular pairs of height k. Let the fixed smooth-output toy row map B=√a I be real, spin-blind, chirality preserving, with a∈(0,1). Then compressed centered covariance has both skew singular heights h=ak. By exterior expansion,
\[
 \|\Psi_B\|=p_0(1+h^2),
\]
and its highest degree-four coefficient has magnitude p0 h². Deleting the entire one selected low height makes \(\Psi_{\rm del}=p_0\Omega\), so
\[
 \|\Psi_B-\Psi_{\rm del}\|\ge p_0h^2.
\]
All these are undivided finite coefficients. For one added microscopic complete Kramers pair with a weight t (row amplitude √t), the directional mass matrix is M=R†R with chirality weights a+t on this line and a on the opposite line. The actual positive norm polynomial is
\[
 p_M(t)=p_0[1+a(a+t)k^2],
\]
so its linear coefficient \(c_e=p_0 a k^2\). There is one such first-coordinate line per chirality, and the two have equal cost. This is the same mathematical type of single fitted positive paired producer used in D01's actual fixed output norm bound.

Let q_N=a and choose h=a^{-ε} for fixed ε∈(0,1). In a two-point toy vacuum law E0, put probability δ=h^{-2}=a^{2ε} on the above low height k=h/a and probability 1−δ on an inert K=0 configuration. Then c=(1+(h/a)^2)^−1/2 ≲a^{1+ε} on the low event. This normalized E0 is compatible with a single nonnegative underlying law μ and p0 weighting: if p_L=c², p_H=1, take μ(L):μ(H)=(δ/p_L):(1−δ), normalize their sum and use one common \(Z_0=\int p_0dμ\). No independent sampling or signed law. Fix the coarse observed gauge A constant, so the corresponding bounded coarse-density test also holds trivially.

The known types of abstract bounds are all uniform:
- \(\|B\|_{HS}^2=4a\).
- \(q_N\mathbb E_0\|BK\|_{HS}^2=4a\,δ\,a k^2=4δ h^2=4\).
- On the selected low window, \(\mathbb E_0\|A_{\rm low}\|_1=4δh=4a^ε\to0\), exactly the same small power supplied by Sharp(3) for u~a^{1+ε}, q_N=a (up to fixed constants).
- \(Z_0^{-1}\int\|\Psi_B\|dμ=\mathbb E_0(1+h^2{\bf1}_L)=2\).
- \(q_N Z_0^{-1}\int\sum_e c_e\,dμ=2a\,δ\,a k^2=2\), a bounded single added fitted Kramers-pair positive producer. More generally each of its complete output-paired coordinate coefficients is nonnegative and at most that total.

Nevertheless
\[
 Z_0^{-1}\int\|\Psi_B-\Psi_{\rm del}\|dμ\geδh^2=1.
\]
Thus even absence of inter-height cancellation, pointwise positivity of the entire fixed output directional mass polynomial, one extra fitted microscopic pair source with bounded same-law coefficient integral, and vanishing two-row Sharp low tail do **not** imply full exterior low deletion. The obstruction is concentration of highest-degree paired coefficient on a small vacuum-probability event. A bound of \(\int p_0 h^2\) is not uniform integrability of this positive coefficient across microscopic spectra. Need another source estimate (actual higher marked joint moment, stronger low spectral rare-event suppression under the positive paired output measure, or local state-specific structure of actual Wilson law). Arbitrary output history spectators do not repair this counterexample because A can be constant. The original physical gauge+fermion measure may have additional structure not represented here; this note rules out a deduction from the named estimates alone.

A related failed operator inequality is worth recording: adding a microscopic paired line gives \(2p_M c_e=\sum_{\alpha=1}^2\|v_{e,\alpha}\wedge\Psi_B\|^2\) on regular fields by comparing linear t coefficients of squared full-ket norm. These are one-creation *dressed* moments on the same state. It is false that the norm of double creation is bounded by the product of these dressed single norms divided by \(\|\Psi_B\|\). Already on \(1+h\eta_1\eta_2\), single creation norm is 1 while double creation norm is 1, but normalized single metric has entries (1+|h|²)^−1; anomalous covariance restores the larger double norm. Using only this metric would lose a factor growing like |h|. A genuine paired two-row joint receiver is still needed.

**Stronger finite marked observation.** Add two extra fine Kramers pair lines, one on each chirality, with independent weights t,s. The same positive directional polynomial is \(p_M(t,s)=p_0[1+(a+t)(a+s)k^2]\). Its mixed coefficient is \(p_0k^2\), and the two-fitted-mark scaled integral is \(q_N^2\mathbb E_0[k^2{\bf1}_L]=a^2δk^2=1\). A duplicated same-chirality line has vanishing complete repeated-pair coefficient. Hence uniform bounded two-added-pair positive coefficients, in this saturated finite rank toy, also do not force low tail to vanish. One needs genuinely low-selected smallness or uniform integrability, not just another bounded same-law unselected coefficient.

**Sufficient next estimate.** At fixed output dimension \(d_s\), nilpotence of exterior multiplication by \(Q_{\rm low}=\eta^T H_{\rm low}\eta/2\) and \(\|Q_{\rm low}\|\le\|H_{\rm low}\|_1/2\) show that on regular \(p_0>0\) a sufficient condition is
\[
 Z_0^{-1}\int_{p_0>0}p_M
     \sum_{j=1}^{\lfloor d_s/2\rfloor}\|H_{\rm low}\|_1^j\,dμ\longrightarrow0.
\]
This is genuinely joint under the actual positive output ket norm, not the named p0-weighted Sharp two-row bound. Alternatively, use convergence in p0-probability of the low covariance together with uniform integrability of both full and deleted ket norms divided by p0 under E0; on a p0-small tail the uniform integrability supplies vanished expectation, on bounded full and low-small event the finite polynomial continuity controls the difference. A bound only on full ket norm but not deleted one fails in cancellation examples. At singular \(p_0=0\), both conditions require an extra undivided estimate of the actual low-deletion difference integrated under μ/Z0. Original Sharp removes only positive-height two-row contributions there; higher saturated coefficients are not zero. An actual low-selected positive paired source estimate could replace these sufficient norms by a sharper finite-degree complementary source bound.

D01 independent NARROW ACCEPT (22:54 UTC): exact quaternionic CS block, normalized p0=c², quartic coefficient p0h², added fine directional source coefficient p0 a k², common μ construction and all stated numerical bounds, toy not actual Wilson law; dressed single creation does not bound double creation. D01 also noted a global smaller scalar mass m=a²/Q² produces an extra δ m² k²=O(a²/Q⁴) here, so a bounded raw ratio at that smaller scale does not by itself provide the missing low full-ket control. B7 peer requested on same exact finite source.

## Actual sharp complementary low-source target (massless regular block)

A more targeted sufficient condition uses the actual B7 all-label grouped minor sum, not the crude p_M times norm power. On regular p0>0, fix external degree 2r and actual physical signed row list from B_s. For a whole-height selected low subset E (positive heights c≤u), define \(D_{w,\ell}(L)\) to be the same nonnegative weighted physical selected Gram minor sum \(D_w(L)\), but restricted to mode-label subsets containing at least one whole selected low height. Equivalently \(D_{w,\ell}=D_w-D_{w,\mathrm{outside}}\) in the same fixed actual paired mode basis; this is a **Cauchy–Binet positive difference**, not the invalid Loewner comparison of pinched directional matrix. It uses literal common spectral labels, not independent coordinate masks.

The original B7 all-label minor/Cauchy–Schwarz bound for absolute grouped variation with at least one low height restricts its shared summation to these same mode subsets in BOTH complementary factors. Therefore
\[
 G_{\rm low}\le p_0\sqrt{(2r)!}
   \sum_{|L|=r}\sqrt{D_{|K|,\ell}(L)D_{|K|,\ell}(L^c)}.
\]
The same termwise positive interpolation gives \(D_{|K|,\ell}^2\le D_{1,\ell}D_{|K|^2,\ell}\) and \(D_{1,\ell}\le C_r E_0^r\) by actual bounded row energy \(E_0\). Consequently, applying Hölder on the same actual gauge law with p0 inside both factors,
\[
 Z_0^{-1}\int G_{\rm low}\le
 C_{s,d,r} E_0^{r/2}\sum_L
 [Z_0^{-1}\int p_0 D_{|K|^2,\ell}(L)]^{1/4}
 [Z_0^{-1}\int p_0 D_{|K|^2,\ell}(L^c)]^{1/4}.
\]
This uses actual selected minor positivity and no p_M-weighted inverse or divided source. On smooth fixed output \(E_0\le C_\eta a^{1-\eta}\), q_N~a^{1±η}; hence it would suffice to show, for each fixed r and actual complement L, \(q_N^r Z_0^{-1}\int p_0 D_{|K|^2,\ell}(L) \le C a^{\zeta_r}\) for some positive ζ_r at a cutoff u=a^{1+γ}, or an analogous mixed complementary estimate where the product yields positive gain. At r=1 the original single positive producer gives uniform \(q_N\int p_0 D_{|K|^2}\), but NOT low-selected power in this quadratic moment; toy saturates it. For r>1 unselected positive producers with all microscopic paired profiles overlapping are not automatic because original collision/scalar subtractions must be accounted; even their uniform cap would not imply low-selected power. This is the actual missing source on the regular stratum. At singular fields, no division by p0 or K zero height is allowed; retain literal saturated exterior coefficient and require its own low positive-height deletion estimate. The toy demonstrates that the missing low-selected power is substantive, not an artifact of Cauchy–Schwarz.

Why the U13 selected Gaussian/Borel source supplier cannot directly settle this: original Local §1 admits bounded Borel functions only on fixed finite stencils, adds every potential link read to the held component, and charges that fixed support per occurrence. The adaptive spectral projector E_{c≤u} is a global observable of the fine operator. Treating it as a bounded Borel spectator requires every potentially read link, not a local current stencil. Smooth functional calculus approximation at a cutoff u→0 has no uniformly fixed support; representing inverse/indicator by an extended kernel can have physical range diverging at the target u=a^{1+γ}. Original common selected covariance/Gaussian cover estimates would charge the full actual enlarged read and do not give a low spectral rare-event probability. Thus a genuinely global same-law spectral source bound or a new local approximation with paid error is necessary; no direct insertion into existing conditional Gaussian receiver. This is a source scope limitation, not a proof that a refined approach is impossible.

## Gate scope: preserve physical saturated residue
Original frozen U1 SCORE U08 requires actual source-weighted critical/rough/near-zero mode control, not every low coefficient vanishing; U09 explicitly uniform shrinking physical low-tail for all required opposite-Weyl tests and contacts. Original frozen U08 scope notes Edges §1 quaternion block: two-slot weight c√(1−c²), fully saturated four-slot −(1−c²), so a tiny line can retain nonzero saturated contribution and individual q gains cannot be multiplied. Thus do not infer that all same-Weyl or balanced saturated degree4 source must disappear; it can be retained as a physical candidate residue, with correct original singular normalization. The toy obstruction is about a deduction, not a calculated nonperturbative Q correction. B7's accepted positive-residual K_m−1/m=−D/(mD_m) replaces/deletes opposite-Weyl whole low positive heights at u=a^{1+γ}, deterministic trace ≤||B||²u/m², with subpower ρ=m/a. This controls shrinking microscopic physical window, not the stronger fixed δ/a-uniform criterion: at u=aδ bound δ a^(−η)ρ^−2 is not uniform. The same positive source derivative offers sharper opposite-Weyl bound (c/m ratio to Hermitian part) for actual low spectral projections, but to remove ρ-loss at fixed physical δ still requires actual same-law low positive moment estimate or exact physical renormalization relation q_N/a. No change of physical unit or grade.
Exact rational finite checker `check_low_selected_toy_exact.py` SHA256 f5e8878c3966a1c4d55bb0bd1658e0b593bfe173a3e274d881fab08c7a9ab2f1, command python u13-step13-native432/check_low_selected_toy_exact.py. Six exact PASS n=2,3,5,10,20,50 with a=1/n², h=n, k=n³; exact 4×4 Kramers K,D,C/J identities, p0 from actual Pf ratio, actual rectangular appended 4/6/8 rows and complete even-subset Pf exterior norm squares, individual and mixed positive paired difference coefficients, reconstructed one underlying μ and common Z0, low two-row=4/n→0 while full norm=2, one-pair=2, two-pair=1, deleted quartic=1. B7 and D01 independent NARROW ACCEPT exact algebra and logical obstruction (not actual gauge law). Native Lean toy draft still unverified; exact rational script supports analytical counterexample only.
