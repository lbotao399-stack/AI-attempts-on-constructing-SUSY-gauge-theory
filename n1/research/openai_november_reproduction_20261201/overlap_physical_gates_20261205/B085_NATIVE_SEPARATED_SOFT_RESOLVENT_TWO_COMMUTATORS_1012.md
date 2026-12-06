# B08.5 separated broad mass marks from original same-history spectral counting

Keep the literal fixed-lambda doubled-source scalar of B085_LITERAL_LOCAL_SPURION_TERMINAL_PFAFFIAN_AND_MARK_SCALES.md, actual width b∼N, τ=2/(b−1), terminal coisometry Q and P=Q†Q (rank r fixed), A=D+τP, Hermitian H=ΓA. The fine overlap D has uniform exponential kernel locality on the native capped support. Real bulk profiles f,g have disjoint spatial supports separated at least cb in the periodic nearest-link metric (the proof also works with any genuine four-dimensional separation). No assumption of locality for P is needed. On a fixed history assume only the counted supplier
\[
 \#\{|\lambda(H)|\le s\}\le C_*(1+(bs)^d),\qquad b^{-1}\le s\le C_0,\quad 0<d<6 .
\]
Count eigenvalues with actual complex multiplicity. Constants can be retained as functions of exterior data if using this under the original weight. Finite-rank comparison gives essentially the same counting condition on bare ΓD; it does not follow from collar locality.

## Off-diagonal high-frequency estimate with the actual terminal retained

Choose a real scalar cutoff v with v=0 on supp f, v=1 on supp g, 0≤v≤1 and Lipschitz constant C/b. Define ad_v B=[v,B]. The Schur test on the genuine exponentially local fine kernel yields \(\|\operatorname{ad}_v^j(\Gamma D)\|\le C_j b^{-j}\), j=1,2, by multiplying each entry by \((v_x-v_y)^j\). For the original terminal τΓP instead use \(\|\operatorname{ad}_v^j(\tau\Gamma P)\|\le C_j/b\) and rank ≤(j+1)r, a sum of multiplications of the same P. Set μ=b^-1 and R=(H+iμ)^-1. Exact inverse differentiation gives, with J=ad_v H,
\[
 \operatorname{ad}_v^2 R=2RJRJR-R(\operatorname{ad}_v^2 H)R .
\]
The hypothesis bounds \(\|R\|_6^3\lesssim b^3\): each dyadic shell \(|H|\sim 2^j/b\) contributes \(O(b^6 2^{(d-6)j})\) to the sixth power. Hence both full first commutators, including terminal, cost \(C b^{-2}\|R\|_6^3=O(b)\). The fine double-commutator costs \(C b^{-2}\|R\|_4^2\). The same dyadic sum bounds this by C for d<4, C√log b for d=4, and \(C b^{(d-4)/2}\) for 4<d<6, always O(b). The terminal double commutator costs \(C\sqrt{r}\,b^{-1}\|R\|^2=O(b)\), even when the supporting cell is large and touches both external regions. These bounds hold for R* as well. Since the cutoff difference is exactly one between the supports, each separated block of \((\operatorname{Re}R)\Gamma\) is therefore O(b) in Hilbert–Schmidt. Neither a localized nor a modified terminal was introduced.

## Feed into the exact raw one-pair-removed pressure

On a regular field let S_R delete one lowest actual skew Takagi inverse pair of CA as in the literal mass source proof. Write it \((I-E)H^{-1}\Gamma\), where E is the rank-two projection onto the corresponding output slots of A^-1, i.e. fine right singular vectors of A. Thus E commutes with H² (E need not commute with H). The removed rank-two block \(E(\operatorname{Re}R)\Gamma\) is O(b) in HS. For the retained difference \((I-E)[H^{-1}-\operatorname{Re}R]\Gamma\), the actual scalar multiplier is \(\mu^2/[\lambda(\lambda^2+\mu^2)]\). Above μ its squared HS shell sum is bounded by \(C b^2\sum_{j\ge0}2^{(d-6)j}=O(b^2)\). Below μ there are O(1) complex modes and, after deleting E, the retained term is bounded by \(C/s_2(A)\) in HS. This last assertion uses the actual right singular decomposition of A, not a guessed eigenbasis for the skew congruence. One gets
\[
 \|\mathbf1_{\supp g}(S_R-I)\mathbf1_{\supp f}\|_{\rm HS}
   \le C(b+s_2^{-1}),
\]
and vice versa; the identity makes no separated contribution. This is the unresolved term of the prior literal scalar note, bounded here in original units. The resulting raw mixed Pfaffian bound is
\[
 |\partial_{st}\operatorname{Pf}(C\widetilde A_{sf+tg})|_0
 \le C\|f\|_\infty\|g\|_\infty
 [b^2|\operatorname{Pf}(CA)|+b^2D_2(A)] .
\]
Indeed the earlier rank terms already cost \(b^2D_2=p_A/(s_1s_2)\) in absolute value, and \(|p_A|/s_2^2\le |p_A|/(s_1s_2)\). For physical broad f,g=O(1/b) the bound costs only the original positive-body magnitude and original two-pair-deflated quantity, not fine volume. For singular histories regularize by \(A+\varepsilon\Pi_{\ker A}\); the Hermitian perturbation is uniformly finite rank on this counted class (the supplier bounds the null multiplicity), the same Schatten sums remain valid, and each extra commutator involving the regulator contributes \(O(\varepsilon b^2)\) in HS at fixed cutoff. The exact raw coefficient is obtained by continuity: the artificial regulator is introduced in the scalar identity as the new A in the doubled-source congruence and is then removed. No division by the singular Pfaffian is used in the resulting estimate.

The counting supplier holds with d=4 on the genuine near-flat class \(U\) whose adjoint links in some gauge are uniformly O(1/b) from the flat AP pi seam. The local Wilson donor gap and finite-range operator norm give \(\|\Gamma D(U)-\Gamma D(U_{\rm flat})\|\le C/b\), independently of volume, and the terminal adds at most C/b even if its transport varies. Weyl and the free linear dispersion bound the count by \(C(1+(bs)^4)\) for s≥1/b. This quantifies an actual class of histories with unchanged Pfaffian, not a replacement source. No normalized weight for that class is asserted. To close the true mass supplier one needs this count (or equivalent weighted Schatten estimates) and complementary pressure under the original physical history, plus mixed higher source and integrated connected matching. A bound of order \(b^4s^2+E_W+1\) does not imply it. No B08.5 or score credit.
