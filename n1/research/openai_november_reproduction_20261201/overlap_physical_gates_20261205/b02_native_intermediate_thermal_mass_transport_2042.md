# B02 negative native contrast at intermediate thermal masses

**Scope.** For the specified sup-small reference halves and canonical pulse slabs, the strongest window below is \(m\gg\epsilon^4\log(1/\epsilon)\) with \(\log(1/m)=O(\log\beta)\). The first part gives a weaker two-leg comparison; the final section sharpens it. The seam integrations are genuine; this does not establish prevalence of the reference halves or the sign at fixed physical mass.

Original two-cut AP, full physical adjoint overlap Pf/Wilson/Haar/strict collar, β=4 log N, \(D_m=m+(1-m)D_0\). Take a shared background U_* made from an arbitrary time-dependent actual half with sup-distance \(\epsilon\asymp\beta^{-1/2}\) to free in a gauge, reflect to assemble the other half, and choose the common identity center seam. Use the canonical small fixed pulse/B slabs for the genuine four-row reflection kernel. The previously proved native full negative contrast at \(M=C_0\epsilon\), with fixed sufficiently large \(C_0\), extends to masses
\[
 m\le M,\qquad m/[\epsilon^3\log(1/\epsilon)]\longrightarrow\infty,\qquad \log(1/m)=O(\log\beta).
\]
For example \(m=\beta^{-3/2}(\log\beta)^2\). This is the full actual seam-integrated result for generic time-dependent thermal-size backgrounds in this **intermediate heavy physical mass** range; \(Nm\to\infty\), not a bounded physical mass or m=0 result. The proof uses the common full background hole factor exact, and controls sparse bad seams under their own true M row laws.

## Arbitrarily time-dependent baseline has local low density O((ε+s+1/N)^4)

Write \(P_s=1_{\{|D_0(U_*)|\le s\}}\) and \(\nu=C(\epsilon+s+N^{-1})\) for small s (large s uses trivial bounds). The uniformly gapped Wilson sign resolvent identity yields \(\|D_0(U_*)-D_f\|_{\ell^p\to\ell^p}\le C\epsilon\) for every \(1\le p\le\infty\): finite-stencil Wilson difference is O(ε) in all p, while each imaginary gapped resolvent has true kernel \(C(1+t²)^{-1/2}e^{-c d(x,y)}\) by exponentially conjugating the finite Wilson stencil; absolute row/column Schur/Young bounds and integration prove the claim. No time translation of actual U_*.

For the additive free resolvent \(R_\nu=(D_f+\nu)^{-1}\), Fourier multiplier derivative estimates \(C_\alpha(\nu+|k|)^{-1-|\alpha|}\) near its unique zero give kernel \(C_L(1+r)^{-3}(1+\nu r)^{-L}\) on the infinite lattice: dyadic shells h≥ν have contribution \(C h^3(1+hr)^{-L'}\) by integration by parts, and include the smooth inner ball of scale ν. The rest is uniformly analytic/smooth. Use the exact AP signed periodization to transfer the \(\ell^q\) Young norms on the torus for ν≥c/N; noncentral image sums are uniformly bounded by choosing L large. Thus for an increment \(0<1/p-1/q<1/4\),
\(\|R_\nu\|_{p\to q}\le C\nu^{4(1/p-1/q)-1}\).
For any \(f\in\operatorname{Ran}P_s\), write \(f=R_\nu[(D_0(U_*)+\nu)f+(D_f-D_0(U_*))f]\). Normality gives \(D_0P_s=P_sD_0P_s\) with 2→2 norm≤s. Inducting \(2\to8/3\to4\to8\to\infty\) in increments 1/8 yields
\(\|P_s\|_{2\to\infty}\le C\nu^2\), hence local \(\operatorname{Tr}P_s(x,x)\le C(\epsilon+s+N^{-1})^4\). This is the actual near-free spectral projection, not free Weyl count assigned to each site. Use dyadic singular shells and \(a_m(s)=m²+(1-m²)s²\) to obtain actual per-site squared mass inverse column
\[
 \|G_{*,m}\delta_x\|_{\rm HS}^2\le C(1+\epsilon^4/m^2)
\]
(uniform M,m in the stated range, ε≥1/N). Thus for the fixed-rate temporal halo W of the bounded pulse/B slabs and both seams, \(\|G_{*,m}W\|_{\rm HS}+\|WG_{*,m}\|_{\rm HS}\le C N^{3/2}(1+\epsilon^2/m)\), while at M this is O(N^{3/2}). Exact same-history mass resolvent difference yields
\[
 \|W(G_{*,m}-G_{*,M})W\|_1\le C N^3 \Delta_m,\qquad
 \Delta_m=M(1+\epsilon^2/m),
\]
using the two HS legs and \(\|D_M-D_m\|\le CM\). No inverse of the actual pulse-updated soft block was estimated by its free spectrum.

## Compare actual lower-mass and heavy odds matrices, including arbitrary seams

For each pulse branch pair and each actual admissible seam V, \(D_{\mathrm{corner},m}(V)-D_{*,m}=W K_m(V)W\). Exact gapped Wilson sign factor gives \(\|K_m\|\le C\), \(\|K_m\|_1\le C N^3\), and \(K_m=(1-m)K_0\). Let \(L_m(V)=I+K_m(V) W G_{*,m} W\), so the physical relative Pf is \(|\det L_m(V)|^{1/2}\). The actual massive inverse and Woodbury give
\(\|L_m^{-1}\| \le 1+C/m\) (indeed \(L_m^{-1}=I-K_m W G_{\mathrm{corner},m}W\)), and \(\|L_m\|\le1+C/m\). Exact trace-norm difference \(\|L_m-L_M\|_1\le C N^3\Delta_m\) follows from bounded heavy weighted inverse, shared K scaling and previous same-history bound.

Fix a sufficiently small \(\delta_0\) and let \(n_{\rm bad}(V)\) count actual seam links at distance >δ0 from either \(\pm I\), n=2N³ total seam links. Clamp each bad site to a center, obtaining a comparison matrix \(V'\). The resulting fundamental field need not obey the smooth crossing collar (center signs may mismatch), so **do not treat it as a physical seam sample**. Adjoint links ignore these signs; the clipped configuration's adjoint Wilson kernel is gapped by its sup-small actual stencil perturb from the admissible U_* (canonical B/pulse small fixed, tiny adjoint seams), and the algebraic sign difference is legitimate. At M true far/near slab inverse bounded via free weighted Neumann \(\epsilon/M\ll1\), so the clipped heavy \(L_M(V')\) is uniformly invertible by the small pulse+δ0 K. Trace-norm difference \(\|K_M(V)-K_M(V')\|_1\le C n_{\rm bad}(V)\) uses exact gapped sign two-resolvent difference, one finite-rank stencil change per clipped seam link, no inadmissible fundamental interpolation. Hence the actual heavy \(L_M(V)\) has at most \(O(n_{\rm bad})\) singular values below a fixed tiny threshold, and \(L_m(V)\) at most \(O(n_{\rm bad}+N^3\Delta_m)\) by singular-value L1 majorization. For both singulars above the threshold log is Lipschitz; on exceptional indices the true physical inverse and norm bounds cost at most \(C\log(1/m)\) each. We obtain pointwise genuine
\[
 \left|\log\frac{p_m(U_\mathrm{corner}(V))/p_M(U_\mathrm{corner}(V))}
                           {p_m(U_*)/p_M(U_*)}\right|
 \le C\log(1/m)\,[\,N^3\Delta_m+n_{\rm bad}(V)\,].
\]
The first term is \(o(N^3)\) under the stated m scaling; the shared global background ratio cancels exactly across the four. No approximate determinant relative bound survives a massless floor in this argument; m>0 is necessary here.

## True heavy-conditioned bad-seam exponential moment and integration

The canonical B coercivity persists uniformly for small arbitrary bulk sup ε; actual matching geometries at each cut make common bare seam law \(\nu_\beta\). Use the previously verified Gaussian bad-set pressure proof (true positive collar as in that proof), with its auxiliary radii \(\delta=\eta=A(\log\beta/\beta)^{1/3}\) below fixed δ0. Its sector tail costs \(\exp[-c\beta\eta\delta^2 |R_\delta|]\), times \([\beta^{3/2}\eta^{-C}]^{|R_\delta|}\), with full Gaussian determinant normalization error \(o(n)\), and \(n_{\rm bad}\le |R_\delta|\). Inserting \(e^{2t n_{\rm bad}}\) with \(t=C\log(1/m)=O(\log\beta)\) still yields bare log moment \(o(n)\): choose A large fixed to absorb these additional powers of β in the same estimate. Heavy Pf ratio to true pinned anchor has upper \(e^{C\sum d_x}\) and normalization lower \(e^{-o(n)}\), from the existing bounded two-ended mass-M seam pressure. Its bare second moment is \(e^{o(n)}\) by actual Wilson coercivity and Gaussian concentration. Cauchy therefore gives
\[
 E_{\nu_{M,\mathrm{corner}}}e^{t n_{\rm bad}}=e^{o(n)}
\]
in **each actual heavy Pf-conditioned seam row**, keeping the same both-cut Haar/collar/Wilson and coefficients. Jensen or reciprocal Cauchy gives paired lower \(E e^{-t n_{\rm bad}}\ge e^{-o(n)}\). Hence the pointwise true ratio bound integrates on both sides, giving each original \(K_{\mathrm{corner}}(m)/K_{\mathrm{corner}}(M)=[p_m(U_*)/p_M(U_*)]e^{o(n)}\). The shared bulk ratio cancels in the four signed contrasts exactly. Thus the established negative full heavy contrast persists to the stated intermediate mass scale at arbitrary time-dependent thermal-amplitude sup link backgrounds. No inference about full ambient prevalence of these sup-constrained backgrounds, or continuation to physical \(m\asymp N^{-1}\), follows. The singular-value exception payment \(M\epsilon^2/m\) and bad-site tilt beyond \(O(\log\beta)\) identify why this method alone stops above bounded physical masses.
## Sharper same-history spectral trace and β^-2 intermediate window

The two-HS estimate can be improved because \(G_{*,m}-G_{*,M}\) is normal and a function of the **same** \(D_0(U_*)\). Its polar factor commutes with its modulus, so Schatten Cauchy gives
\[
 \|W(G_{*,m}-G_{*,M})W\|_1\le \operatorname{Tr}(W^2|G_{*,m}-G_{*,M}|).
\]
On a mode with singular value s, the modulus is \((M-m)|1-\lambda_{D_0}|/(|D_m||D_M|)\le C M/[(m+s)(M+s)]\). For \(s\lesssim\epsilon\asymp M\), the actual local spectral projection density just proved is \(O(\epsilon^4)\); the contribution per site is at most \(C\epsilon^4/m\). At \(s\gtrsim\epsilon\), each dyadic shell of scale s has local density \(O(s^4)\), with inherited factor \(O(M/s^2)\); summing gives \(O(M)\) per site. Summing the true W weight yields the stronger \(N^3\Delta_m\) estimate with \(\Delta_m=M+\epsilon^4/m\). All subsequent odds, arbitrary seam clipping, native heavy exponential-moment and conditional integration proofs are unchanged. Hence the actual full negative contrast persists already for \(m\gg\epsilon^4\log(1/\epsilon)\), \(\log(1/m)=O(\log\beta)\), e.g. \(m=\beta^{-2}(\log\beta)^2\). This is still heavy physically \(Nm\to\infty\), and does not reach \(m\asymp N^{-1}\).
