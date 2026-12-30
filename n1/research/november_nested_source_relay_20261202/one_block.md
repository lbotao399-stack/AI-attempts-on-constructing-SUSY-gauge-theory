# Single actual Wilson block: local November-style calibration jets are exponentially insensitive to placement of the spin twist

Issue #16 (E07/T1 supplier, no closure or ownership change). Input `main`: 2bc49aaff6fcbe8e9540c05a3938772989327073. Wilson–Majorana route only. Human operator Li Botao; OpenAI ChatGPT technical derivation; separate internal analytic review by the ChatGPT continuum lane. No external or milestone review is asserted.

**What is proved.** For the *actual first exact Haar–Majorana block* at fixed coarse links, take the quotient of the marked and unmarked densities before integrating the retained coarse fields, and read any fixed local retained-Grassmann and coarse-gauge jet. Changing the axis that carries antiperiodicity changes this jet by an exponentially small amount. The proof works uniformly on the entire compact gauge domain and the original signed mass interval. It does not replace the physical final signed expectation by a positive measure or divide by an unpinned Pfaffian.

## Donor and recipient interfaces

The November QCD source [Target/Calibration.lean, lines 100–108, 168–175 and 193–205](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean) uses `SourceRead.TaperHol.test` and `Matches` on a ratio of transported marked to unmarked densities before the final stop integral, with retained Grassmann jets. This supplies the **calibration architecture**, not a massless-Majorana input. Use the recipient's pinned [exact_blocking.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/stage30_20261124/wilson/exact_blocking.md) §§1–4, in particular its actual fixed-product Haar fiber and its original kernel (3)–(6), and [gap_and_locality.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md) (7)–(17). This does not use a Dirac determinant as a Majorana density.

## A. Fixed-background comparison, including the scalar fine Pfaffian

Let \(3\mid N\), \(V=N^4\), \(|m|\le 1/2592\). Take the actual increasing-coordinate \(3^4\)-cell forest average \(Q\) and set \(L_\sigma=D_{W,\sigma}(m)+Q^\sharp Q\), \(G_\sigma=L_\sigma^{-1}\) for spin signs \(\sigma\in\{\pm1\}^4\). Here \(\sharp\) is the inverse-word transpose continuation of the real adjoint. Compare two spin placements \(\sigma,\sigma'\) with each changed seam between coarse cells. No forest path crosses those seams. On the original chart of radius \(R_0=1/(1024M)\), \(M=2592\), put \(\lambda=1/(512M)\). For either spin placement, and for the homotopy \(L_{\sigma,t}=I+t(L_\sigma-I)\), \(0\le t\le1\), the source's Schur/conjugation proof is unchanged: the real gap is at least \(1/M\), analytic perturbation is at most \(3/(32M)\), and off-diagonal weighted bounds only decrease by the factor \(t\). Thus \(\|{\bf1}_A G_{\sigma,t}{\bf1}_S\|\le4M e^{-\lambda d(A,S)}\).

Identify the two local source systems in one common lift of the contractible patch to the covering lattice. This includes the fine spinor rows, the retained coarse slots, their stencils, and the original thermal continuation of any patch-supported supersymmetry parameter. The comparison is of the **same local algebra in those frames**, not of equal numerical profiles written in globally different seam gauges. Blockwise changes of spin frame move each \(\mathbb Z_2\) seam by any multiple of three. They conjugate \(L_{\sigma,t}\) by the diagonal site sign and identify the retained spinor frames by the corresponding coarse sign. Because \(Q\) stays within each cell, the pin is unchanged. Across all differing seams \(\Delta L=L_\sigma-L_{\sigma'}\) is supported at both endpoints of the changed hops, a union \(S\); the total operator norm is at most \(32\) on the complex chart (eight oriented hopping terms, each at most two from the continued transport and at most two from the sign change). The resolvent identity then gives
\[
 \|{\bf1}_A(G_\sigma-G_{\sigma'}){\bf1}_A\|
 \le 512M^2 e^{-2\lambda R}=:\delta_R
\]
if both frames are identified on \(A\) and the seams are at distance at least \(R\). For rows supported in a patch of max-coordinate radius \(r\) including the relevant whole coarse cells, one may take \(R=\lfloor N/2\rfloor-4-r>0\) by placing the seams in opposite cell faces.

For the oriented fine weight \(w_\sigma=3^{-6V_c}\operatorname{Pf}(CL_\sigma)/\operatorname{Pf}(C)\) use the logarithm obtained along \(L_{\sigma,t}\), starting at the identity. For real compact links the actual Wilson and pin matrices satisfy \(L^TC=CL\) and \(L^\dagger=\gamma_5 L\gamma_5\), exactly as in [determinant_local_norm.md §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/stage30_20261124/wilson/fine/determinant_local_norm.md). The real sign in each spin transport preserves both relations. They persist along \(L_t\), so \(CL_t\) is skew, \(\det L_t\) is real and nonzero, and \(\det L_t>0\) by continuity from the identity. The square of the normalized Pfaffian is \(\det L_t>0\), so the normalized Pfaffian is real and positive by continuity from 1. At complex links no positivity is asserted, but the nonzero Pfaffian and its homotopy logarithm are holomorphic. Its logarithmic derivative is \( \frac12\operatorname{Tr}[G_{\sigma,t}(L_\sigma-I)]\). For \(t>0\) the difference of the two matrix integrands equals \(G_{\sigma,t}\Delta L G_{\sigma',t}\), from \(G_t(L-I)=(I-G_t)/t\) and the resolvent identity. It extends to \(t=0\). For **each** trace root \(x\), the diagonal trace of the original difference is invariant under the independent blockwise spin-frame changes of the two integrands. Move both sets of seams far from that root, with distance \(R_*= \lfloor N/2\rfloor-4\). Bound the diagonal via the two exterior resolvents. Taking the trace over the 12 spin/color positions, summing roots and integrating \(t\) gives
\[
 |\log w_\sigma-\log w_{\sigma'}|
 \le \eta_N:=3072M^2 V e^{-2\lambda R_*}.
\]
In particular this is a **relative** fine weight comparison, not an additive comparison of exponentially large determinants. The two operators may differ in a seam-sized rank; that rank is not multiplied by the trace bound.


## B. Actual Haar fiber and quotient, including retained local sources

For each fixed real coarse gauge field, solve the selected last fine links from the exact gauge product; keep all other fine links as product Haar variables, with the original Wilson weight. Each coarse link variation by \(\exp(z_e)\) varies just its selected solved fine link by a conjugate of \(\exp(z_e)\), preserving its complex Pauli norm. Write \(W_\sigma=e^{-S_W/g^2}w_\sigma\). The trace log and the inherited bound \(\|L(z)-L(0)\|\le96\rho\) give \(|\log[w_\sigma(z)/w_\sigma(0)]|\le1152 M V\rho\) on simultaneous link norm \(\le\rho\le R_0\): apply \(\|\log(I+X)\|\le2\|X\|\) to \(X=G_\sigma(0)(L_\sigma(z)-L_\sigma(0))\), with \(\|X\|\le3/32\). For the Wilson action, there are \(6V\) plaquettes and the variation of each fundamental four-link word is at most \(e^{8\rho}-1\) in norm, using a conservative \(2\rho\) per oriented factor. With the action's factor of two and the trace bound, \(|\Delta S_W/g^2|\le384V g^{-2}\rho\). Hence at
\[
 \rho_N=\min\{R_0,[8V(1152M+384g^{-2}+1)]^{-1}\},
\]
one has \(|\log[W_\sigma(z)/W_\sigma(0)]|\le1/8\) on every fiber point. The denominator \(B_\sigma(z)=\int W_\sigma(z)\,d\mathrm{fiber}\) is nonzero there by positivity **at real \(z=0\)** and \(|B_\sigma(z)-B_\sigma(0)|\le(e^{1/8}-1)B_\sigma(0)\). The complex normalized weights \(\mu_\sigma=W_\sigma\,d\mathrm{fiber}/B_\sigma\) have total variation at most two. Write \(\delta=e^{\eta_N}-1\). At each fiber point the ratio \(W_\sigma/W_{\sigma'}=1+q\) has \(|q|\le\delta\); indeed the gauge factors cancel in the ratio. Therefore \(\mu_\sigma=(1+q)\mu_{\sigma'}/(1+\mu_{\sigma'}(q))\). Since the complex total variation of each \(\mu\) is at most two,
\[
 \|\mu_\sigma-\mu_{\sigma'}\|_{\rm TV}
 \le \frac{6\delta}{1-2\delta}\qquad (2\delta<1).
\]
For \(\eta_N\le1/8\) this is at most \(32\eta_N\); for larger \(\eta_N\) the bound four gives the same conclusion.

Keep \(d\) coarse Grassmann slots in the local patch, and \(n\) odd sources for full original fine rows \(F\) in that patch. Set all other Grassmann variables to zero **only for reading this jet**, never in the physical blocked density. The exact exponent from (6) of the recipient is
\[
 X_\sigma=-\tfrac12\chi^TC(3-3QG_\sigma Q^\sharp)\chi
  +\sqrt3\,\eta^T F G_\sigma Q^\sharp\chi
  -\tfrac12\eta^T F G_\sigma C^{-1}F^T\eta.
\]
Patch frames, \(Q\), and local rows are the same in both spins. Let \(D=d+n\) and \(F_*\ge2\) bound the norms of the supported rows and the relevant endpoint averages on the complex chart. In the exterior coefficient \(\ell^1\) norm one can take
\(\|X_\sigma\|_1\le C_*=\tfrac12 D^2(3+6M)F_*^2\) and \(\|\Delta X\|_1\le J_*=\tfrac32 D^2 F_*^2\delta_R\), using \(\|G_\sigma\|<2M\) and measuring \(Q^\sharp\) columns in \(F_*\). These overbounds count the two off-diagonal blocks of the mixed term. Put \(P_D(u)=\sum_{j=0}^{\lfloor D/2\rfloor}u^j/j!\). Because each exponent is quadratic in the fixed slots, its exponential terminates and has norm at most \(B=P_D(C_*)\), even if the row bounds grow polynomially with \(N\). The even exponents commute; integrating their straight interpolation derivative yields \(\|e^{X_\sigma}-e^{X_{\sigma'}}\|_1\le BJ_*\). This estimates every coefficient, including coincident slots, without a representation-dependent Pfaffian sign.

Write \(J_\sigma(\chi,\eta)=\int e^{X_\sigma}\,d\mu_\sigma\). Then \(\|J_\sigma\|_1\le2B\) and \(\|\Delta J\|_1\le B(2J_*+32\eta_N)\). The unmarked polynomial \(J_\sigma(\chi,0)=1+T_\sigma\) has exact nilpotent inverse with norm bound \(K=\sum_{j=0}^{d}(2B+1)^j\). The actual ratio \(J_\sigma(\chi,\eta)/J_\sigma(\chi,0)\) differs across the spin placements by at most
\[
 (K+2BK^2)B(2J_*+32\eta_N).
\]
For a gauge-dependent bosonic multiplier on any marked numerator use its complex-chart sup norm in the same argument and keep the unmarked denominator unchanged. Finite linear combinations of ordered coefficients cover local CW (19) and the original source-row contacts; link polynomial factors such as the full clover and its transports are not replaced by their value at the identity. For coordinate jets of multi-index \(\alpha\), Cauchy's estimate multiplies the right side by \(\alpha!(3/\rho_N)^{|\alpha|}\), since three coarse-link coordinates of modulus at most \(\rho_N/3\) lie in the Pauli ball. In particular each fixed jet, after multiplying by any fixed power of \(N\) or \(g^{-1}\), tends to zero when \(g^2=K_0/\log N\) for fixed \(K_0>0\) and \(r=o(N)\). Fixed-order jets of polynomially many retained/source slots may be bounded term by term rather than using the full exponential prefactor; no extensive source convergence is asserted.


For a genuinely local gauge jet, a stronger radius is available. Vary only \(k\) coarse links, and hence at most \(k\) of the selected solved fine links. The changed \(L\) is supported on at most \(82k\) fine sites, by the same hopping-plus-forest support count used in the recipient's (19), valid for a finite replacement as well as a derivative. Then \(\operatorname{rank}[G(0)(L(z)-L(0))]\le 984k\), and the logarithm of \(I+G(0)(L(z)-L(0))\) has its range in that same range. Thus the trace-log estimate above improves to \(94464\,M k\rho\). At most \(6k\) plaquettes are affected, giving \(384 k g^{-2}\rho\) instead of the extensive action factor. One may replace \(\rho_N\) for these jets by
\[
 \rho_{\mathrm{loc}}=\min\{R_0,[8 \max(1,k)(94464M+384g^{-2}+1)]^{-1}\}.
\]
This gives Cauchy constants independent of \(N\) except for the original running coupling. The hypothesis is that only the selected \(k\) gauge coordinates are varied; it does not apply to a joint holomorphic chart-sized deformation of the whole physical lattice.


## Scope

This shows seam-insensitivity of **local calibration data after one actual fine Haar integration**, not equality of the physical electric and magnetic fitted Ward masses. The forest and gauge extraction rule need not be invariant under swapping time and space; rotation changes the stencil as well as spin placement. The result controls the latter and gives a quantitative interface for separately justified hypercubic extraction. In particular a fixed-jet extraction with a proved polynomial-in-\(N\) conditioning margin inherits \(N\) times an exponentially small seam error, but a determinant margin cannot be inferred from this estimate. Neither the remaining coarse dynamics/sign nor the same-trajectory terminal renormalized-source normalization and all-depth locality follow. No E07, E09, or other point is requested.
