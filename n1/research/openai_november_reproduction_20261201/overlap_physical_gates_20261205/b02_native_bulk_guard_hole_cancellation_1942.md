# B02 paired physical vacuum holes: actual common UV and shared half-core cancellation

Original adjoint overlap \(D_m=mI+(1-m)D_0\), both literal AP cuts, native β=4 log N, full actual Pf/Haar/Wilson/collar. The four native entries have the same two host halves in the standard rectangle and their own true Pf-weighted seam law. At the verified generic thermal-link comparison mass \(M\), the full gauge-integrated contrast is negative. This note removes genuine common bulk pressure; it does not sign the remaining near-boundary low holes.

## Exact common-UV vacuum hole with a rank/trace improvement

Put \(a_m(s)=s^2+(1-s^2)m^2\). For each fixed physical history,
\(p_\mu/p_M=\exp[\frac14\sum_j\log(a_\mu(s_j)/a_M(s_j))]\)
when \(\mu>0\), and at zero by monotone limit including unpaired zero-pair powers. For a smooth nondecreasing \(\chi(s)\) equal to zero below \(s_0\) and one above \(2s_0\), define \(U_{\rm UV}(U)=\frac14\sum_j\chi(s_j)\log(a_\mu/a_M)\) and \(h_{\rm IR}=p_\mu/p_M\,e^{-U_{\rm UV}}\in[0,1]\). This is a genuine hole decomposition: for a quartet, thin its Bernoulli mark at M so a retained success has probability \(1-a_\mu/a_M\), and split that bit as the OR of independent UV/IR successes with no-success probabilities \((a_\mu/a_M)^\chi\) and \((a_\mu/a_M)^{1-\chi}\); true zero-mode factors belong wholly to IR. It is not relabeling the same integer total into two additive charges. Conditional gauge history U is preserved.

Compare each actual corner and any of its admissible seams to the **one shared physical bulk history** \(U_*\) (same reflected arbitrary temporal background, with canonical pulse/B and seam changes localized to a fixed number of clock slabs). The Wilson-kernel difference has true rank and Schatten trace \(O(N^3)\) since only surface stencils change. Use uniform canonical Wilson gap g and bound \(\|H\|\le B\): truncate
\[
 \operatorname{sign} H = H B^{-1}\sum_{k\ge0} a_k (I-H^2/B^2)^k
\]
at degree J in its power count, \(0<a_k\le1\). Each real gap-constrained \(I-H^2/B^2\) is a contraction by q<1. The **difference of remainders** between two actual histories in trace norm is \(\le C q_1^J\|\Delta H\|_1\), q<q1<1, by telescoping powers and summing \(q^k+kq^{k-1}\). Polynomial difference rank ≤O(J rank ΔH), by Krylov range \(\sum_{j\le 2J}H_1^j\operatorname{Ran}(\Delta H)\). Thus the actual D0 difference is a sum of rank O(N³J) and trace-norm \(O(N^3q_1^J)\) tail. Singular value interlacing (or Hermitian dilation) pays total variation of the scalar function on the rank part, and singular-value L1 majorization pays Lipschitz on the trace tail. For \(f(s)=\chi(s)\log(a_\mu/a_M)\) extended by zero outside norm range, \(\mathrm{TV}(f)\le C M^2/s_0^2\) and \(\mathrm{Lip}(f)\le C M^2/s_0^3\), uniform \(0\le\mu\le M\ll s_0\). Choose \(J\asymp1+\log(1/s_0)\), q1^J≤s0. Then true uniform
\[
 |U_{\rm UV}(U)-U_{\rm UV}(U_*)|
 \le C N^3 M^2 s_0^{-2}[1+\log(1/s_0)]=o(N^3)
\]
if \(s_0\gg M\sqrt{\log(1/M)}\). This is a surface-scale subtraction valid for arbitrary admissible actual seams and original time-dependent bulk; no probabilistic common-seam approximation.

Writing \(E_{i,M}\) for the original true Pf-conditioned seam law, 
\[
 \log\frac{K_i(\mu)}{K_i(M)}
    = U_{\rm UV}(U_*)+\log E_{i,M} h_{\rm IR} + O(N^3 M^2s_0^{-2}[1+\log(1/s_0)]) .
\]
Proof: exact mass reweight under actual M law, multiply by \(e^{U_{\rm UV}(U)-U_{\rm UV}(U_*)}\) bounded pointwise; this preserves even exponentially small hole probabilities unlike total variation coupling. The common UV term cancels in the signed four rows. If an actual zero-mass entry vanishes, use inequalities rather than undefined log.

The verified generic heavy anchor may take \(M=C_0\epsilon\asymp\beta^{-1/2}\) with fixed large C0, instead of β^-1/4: global Neumann \(\epsilon/M\) only needs a sufficiently small constant, both-ended weighted norms remain uniformly bounded, and area trace error remains O(\(\epsilon N^3\)) hence o(area). For \(s_0=M(\log\beta)^p\), \(p>1/2\), actual expected number of IR retained marks at M is uniformly \(\le C[V M^2 s_0^2+N^3/M]\). Indeed bulk/free op comparison plus finite-slab/seam trace perturbation gives singular count \(N_{\le x}\le C(Vx^4+N^3/x)\) for x≥CM, and sum dyadic shells for \(q_M(s)\lesssim M^2/s^2\) between M and 2s0, with s≤CM costs V M⁴+N³/M including zeros. This is genuine large bulk reduction from \(V M^2\) to \(O(V\beta^{-2}(\log\beta)^{2p}+N^3\sqrt\beta)\), yet still super-area. It does not control relative small-hole rates between the four rows.

## Exact positive square-matrix bulk/guard interface identity

Set \(A=D_0^\dagger D_0\), \(A_m=m^2I+(1-m^2)A\) by GW, with \(\mu^2\le A_\mu\le I\) when \(\mu>0\). For a split P,Q of sites, write t_m=m²/(1−m²) and \(C_m=(A_{PP}+t_m)^{-1/2}A_{PQ}(A_{QQ}+t_m)^{-1/2}\). Exact positive determinant block factorization gives
\[
 p_m=(\det A_{m,PP}\det A_{m,QQ})^{1/4}\det(I-C_m^\dagger C_m)^{1/4}.
\]
All singular values of \(C_m\) are nonincreasing in m because larger t multiplies the earlier C on both sides by contractions (same fixed positive diagonal block). Hence **per-history physical hole** from M to μ is the two bulk principal holes times a nonincreasing interface factor \(\det(I-C_\mu^\dagger C_\mu)^{1/4}/\det(I-C_M^\dagger C_M)^{1/4}\le1\). The diagonal blocks here still depend on opposite links through overlap tails, so don't cancel them as if ownership were exact.

To obtain strict half ownership up to uniform error, use the fixed two-cut guard \(G\) of width \(J_b=C_b\log N\), deep cores \(P^\circ,Q^\circ\), guard projector \(Q_G\) and core complement \(C=I-Q_G\). For any mass \(m\ge N^{-C_m}\), \(A_m\) differs in each core block by a prescribed inverse power (operator and trace) from a strictly half-owned polynomial compression: approximate the gapped Wilson sign with a local polynomial of degree O(log N), choosing guard width larger than its whole stencil range. The resulting \(\tilde D_0^\dagger\tilde D_0\) is positive, and form \(\tilde A_m=m²+(1-m²)\tilde D_0^\dagger\tilde D_0\). Its core block depends only on its own original half links, no actual seams. The true cross-core \(A_m\) entries are exponentially small in guard width by actual overlap locality. True and comparator core inverses are at most m^-2, hence all these errors can be made uniform relative log determinant \(O(N^{-L})\) for arbitrary prescribed L by selecting the constants. Define the exact original guard Schur
\[
 S_{G,m}=(Q_G A_m^{-1} Q_G)^{-1}
\]
on guard range, positive between \(m²\) and 1. Exact Schur gives \(p_m=\tilde h_P(m)\tilde h_Q(m)\det S_{G,m}^{1/4}\exp(O(N^{-L}))\), where \(\tilde h_P,\tilde h_Q\) are the strictly host-half core determinants to power 1/4 (unrelated to the UV hole notation above). Because Q/P branch links are held fixed at each reflected corner, the two **full bulk core** mass ratios pull out of the actual M seam expectation and cancel identically in the signed four entries. This doesn't presume approximate equality of original seam measures. The mass transport reduces, to uniform \(O(N^{-L})\) error, to the four actual guard pressures or guard hole means. It works without UV/IR spectral threshold and exactly at bounded positive physical mass \(c/N\); at m=0 no polynomial floor, so do not import this core approximation without an independent zero-mass estimate.

## Actual boundary-exposed occupation as the residual signed current

The true guard Schur increases in m by positive inverse compression monotonicity; hence per-history guard hole \(\det S_{G,\mu}/S_{G,M}\) ≤1 for \(\mu\le M\). Its native log-derivative has an exact occupation form:
\[
 \partial_{\log m}\log\det S_{G,m}^{1/4}
 =\tfrac12\operatorname{Tr}(\mathcal P_{G,m} B_m),\qquad
 B_m=m^2(I-A)A_m^{-1},\quad
 \mathcal P_{G,m}=A_m^{-1/2}Q_G(Q_G A_m^{-1}Q_G)^{-1}Q_G A_m^{-1/2}.
\]
Differentiate the inverse positive compression; \(\mathcal P\) is the exact orthogonal projection onto \(A_m^{-1/2}\operatorname{Ran}Q_G\). Thus residual mark reads true **resolvent-weighted boundary exposure** of each spectral mode, not its hard rank or unweighted occupancy. In any eigenmode of A its weight lies in \([0,\min(1,a_m(s)^{-1}\|Q_G\phi_s\|^2)]\) since \(S_{G,m}\le I\). The guard seam law defined by weighting actual bare geometry with \(\det S_{G,m}^{1/4}\) agrees pointwise relatively \(1+O(N^{-L})\) with the **original physical conditional seam law** because factored core weights are constant in the row. Thus one may integrate this derivative over m and take its signed four-row mean under the actual laws with negligible error (mark bounded by \(|G|/2\), polynomial). This is an exact common-host bulk cancellation and a precise actual boundary low mark test. Crude guard rank \(|G|=O(N^3\log N)\) over a log mass interval still costs \(O(N^3\log^2N)\), not sufficient. Neither the pointwise monotonic interface depletion nor the per-history boundary projection fixes the diagonal-versus-crossed mean or actual low-mass RP sign.
