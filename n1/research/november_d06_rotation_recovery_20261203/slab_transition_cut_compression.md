# Uniform source-slab electric compression of the original transition measure

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626. Native Dot root derivation. Candidate requiring a distinct AI review. Input c03e89f741c884536a8ded7adde2dd4b97a318fc. No Codex; no replacement of the physical spectrum.

**Pinned original ingredients.** Native positive half-cylinder kernel, all-AP spin structure and both bond midpoint cuts: PR53 at 548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_all_ap_reflection.md blob be98d82487246de323997d672db2f502a037ea08 and critical_mass_subpole_signed_chessboard.md blob f2f17d338387bba7ef075c905fcffe116fae9151. Native source_transfer_theorem.md at dca73e7869c364b5a1a712f1da1ce65a6974ef6a blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5, Eqs(19)-(25). Original all-axis scalar slab identity axial_transfer_dyadic_decay.md blob 96e4ef7fe389879ec7360f227d3af72d4ff88517 §§1–2; same complete gauge-only q_r source and original signed centering, odd slab length L=O(r), r=O(beta² log beta), bound ||F_p||_infty <= C N^(3/2) beta². The physical transfer is X=K^(1/2)(v F_m)K^(1/2) on the native Gauss space, Z=Tr X^N. This uses the **original** strict subpole running beta=4 log N/K_0 on compatible even N. It is not a RP assertion on the positive representative mu_r. 
   
Use the one-cut tail of original_electric_slice_tail.md (Git blob bb5b154421d97e7c542fb6d7441a7f34e2e0a731, SHA256 6abeec484e48c063f25d56ae1a47f9865b73b9eb92857bc593f73ab86eede058). In its notation P_J projects to j_e<=J/2 on each electric link at that cut, acting trivially on full Fock and restricted to the neutral subspace; J=ceil(beta log(2+beta)). Q=1-P_J. Write delta_N=||omega||_TV O(N³)(2e beta/(J+1))^(J+1)=sp, where sp means faster than any prescribed inverse power of N, and the bound is uniform in the selected cut. For *every* open half word B_H of a bounded gauge-invariant history H with no crossing link marked at either midpoint cut,
   
    ||Q B_H||_HS²/Z <= delta_N ||H||_infty²,
    ||B_H Q||_HS²/Z <= delta_N ||H||_infty²,
    ||B_H||_HS²/Z <= ||omega||_TV ||H||_infty².
   
The first two use the one-cut insertion separately at each cut (reverse the half-word for the second). No commutativity of X and P_J. The last uses the exact reflected sewing: Tr B_H B_H* / Z = omega(H Theta H) >=0, bounded by signed total variation. This does not require a nonnegative pointwise Pfaffian.

**All original transition windows, all disjoint slab separations.** Let A=A_p be the actual open L-slice slab of the mean-centered q_r spatial Fourier sum F_p, padded with an unmarked slice if needed so that its complete read is strictly inside the two midpoint cuts. As R89, A_{-p}=A_p*, with no change of normalized source. Fix any real-grid discrete t, L<=t<=N-L, and use the original positive compact transfer eigenbasis (lambda_i>0). Define the signed or complex transition-weighted reading for arbitrary bounded pair multiplier w_{ji},
   
    C_t(w) = (1/Z) sum_{ij} w_{ji} |A_{ji}|² lambda_j^(t-L) lambda_i^(N-t-L).
   
This includes the positive unweighted C_t(1) of R89, any original energy-window restriction, any degeneracy, and any bounded spectral ratio function. It is an actual separated slab transition reading; no modified lattice action or eigenvalue is used.

For integers u=0,...,N/2-L, put B_u=X^u A X^(N/2-L-u). It is exactly an original half cylinder having F_p at the indicated placement, hence has the three bounds above with H=F_p and a uniform norm price. Let b_u=B_u/sqrt(Z), c_u=P_J b_u P_J. The identity b_u-c_u=Q b_u+P_J b_u Q gives
     
    ||b_u-c_u||_HS <= 2 sqrt(delta_N) ||F_p||_infty,
    ||c_u||_HS <= ||b_u||_HS <= sqrt(||omega||_TV) ||F_p||_infty.
   
For the target t choose the two integers u_-=floor((t-L)/2), u_+=ceil((t-L)/2). Their sum equals t-L and both lie in the allowed interval, for every t including the endpoints (N even); for even t-L the two are equal. The original pair weights are exactly the entrywise products
   
    overline{(b_{u_-})_{ji}} (b_{u_+})_{ji}
      = |A_{ji}|² lambda_j^(t-L) lambda_i^(N-t-L)/Z.
   
Thus the pairing C_t(w)=<b_{u_-}, M_w b_{u_+}> is a Hilbert–Schmidt inner product, where M_w is the diagonal operator on the original eigenbasis matrix entries multiplying by w_{ji}. Its norm is <=sup|w|, independent of degeneracies and volume. Inserting and subtracting c_{u_-},c_{u_+}, two applications of Cauchy–Schwarz give
     
    | C_t(w) - <c_{u_-}, M_w c_{u_+}> |
       <= 4 sqrt(delta_N ||omega||_TV) ||F_p||_infty² sup|w|.      (1)
   
In fact the corresponding measures differ in total variation by the same bound, since one may choose w as the phases of the entrywise differences. No odd/even separation loss: the two neighboring half words are essential for t-L odd, rather than treating a fractional power of X as a new physical half. All ratio windows, including the actual physical intermediate band in both orientations, and every finitely polynomial bounded weight on them, are covered by (1). No factor exp(N g_N) and no loss as t/N→0. This is a compression **after propagation to the cuts**; it does not claim the stronger undressed source statement A≈P_J A P_J against all of these weights. The two compressed HS vectors have finite spin support at both ends; M_w still uses the original transfer eigenbasis. In particular the rank of the cut subspace remains exponential in spatial volume, W may take it outside that subspace, and finding its low-energy spectral projector is not solved by the result. No error estimate for arbitrary unbounded w. For odd t-L the approximating entrywise products need not be individually nonnegative.

All estimates hold at each original mass in the admitted strip and for each axis in the same all-AP law. With the actual polynomial F_p price, (1) is sp even after summing the physical Fourier/smearing powers, on the fixed-P and joint calendars. It gives a physically accurate finite-electric representation of the entire separated source transition measure, not just its near-thermal sector or its total covariance. The size and angular dependence of this represented transition measure on the original intermediate transfer spectrum remain unpaid. It cannot justify a transfer-energy gap, infer a relation between one-body Dirac eigenvalues and physical energy, or establish D06/D10. This is an exact reduction of the remaining observable estimate, not a new G or a score change.
