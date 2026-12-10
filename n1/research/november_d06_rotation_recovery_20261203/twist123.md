# R123: actual eight-sector normalization at the compressed mass-wall bridge

D06 Issue #300 / PR #303, human operator Renko6626, native Dot root AI. Original Wilson–Majorana, unchanged frozen acceptance at 496b64b7c802cf87e13431a8b22630ea45a352a2, input PR 46b9bc4d2e951d018f9dce1f5a054ecf4b349d18, live main 30547abd7e244914dc7db866fa854e93794b83bb. All-AP, strict inner negative subpole, beta=4 log N, even compatible native tiling; at each mass before any averaging. No Codex. This is an unnormalized relative-to-untwisted control of actual center-twisted Wilson weights and their compressed representative, **not** an inverse bound on individual electric flux sector partitions.

## 1. The missing comparison is not a large-sup TV test

Use native PR53 at 548321c0d44bf166c895ad11d69bf25978425a54, `critical_mass_subpole_signed_chessboard.md` f2f17d338387bba7ef075c905fcffe116fae9151 Eq(1)–(5), `critical_mass_all_ap_reflection.md` be98d82487246de323997d672db2f502a037ea08, and `temporal_plaquette_transfer.md` 546c14a22e50a603767f9c394d32606853f2811e Eq(1),(5),(6). Also R77 tag_free_log_gibbs.md 5d2fb1f339f1f0f5cae7913395114915e1812569 and R78 compressed_gibbs_heatbath.md 69cec95f49d52927e6a12e564e7cd27e2de68d43, §§1–2. The actual center group G=(Z/2)^3 is represented by center twists on spatial two-torus cuts; J_eta is the corresponding neutral-space involutive unitary commuting with the actual physical positive transfer and all center-blind insertions. Place the chosen center action on temporal plaquettes of a single time cut, as in the native temporal insertion theorem. Denote by W_eta the **positive gauge weight** with those temporal plaquettes flipped in the Wilson action, p the original oriented Pfaffian (adjoint, unchanged under any link-center flip), Z_eta=int W_eta p, with Z_0 the positive original signed partition. In particular Z_eta/Z_0=Tr(J_eta T^N)/Tr(T^N), absolute value ≤1. The ratio W_eta/W_0 has huge sup, so the untwisted TV estimate cannot simply be multiplied by it.

Use the PR53 tiling with box side L~sqrt(beta), N/L even, marked boxes as in the exact positive contact lift; q=exp(-c L^4), M=N^4/L^4. Its original **fieldwise** majorant L_lift(U)=det(I+lambda A)^{1/2} Pf(C(D+H)) bounds the clipped complementary comass M_clip>=|p|. Except on the union of marked internal boxes it equals p>0 and the same inverse floor holds. All box mark indicators are center blind, since the original form uses adjoint transports. The finite local mass insertions Y_0,Y_1 and their complete Grassmann exponentials are center neutral. The lifted weight is exactly the original oriented Berezin integral of prod_B (1+Y_1(B)-Y_0(B)), including when W_eta replaces W_0. No division by a Pfaffian on a bad field.

**Twisted mixed box estimate, normalized by Z_0.** For any disjoint marked set S with each box assigned either of the native types i_B in {0,1}, one has
```
  | Z_0^{-1} int W_eta [ prod_{B in S} Y_{i_B}(B) ]_Berezin |
       <= q^|S|.                                                     (1)
```
Indeed choose two opposite bond-midpoint time planes between tiling boxes (N/L even). The center sheet can be moved to one of those planes: multiply the spatial links on the chosen dual cuts through the intervening time slabs by -I; all spatial plaquettes remain unchanged and the only changed temporal plaquettes are the two end sheets. It is a real Haar bijection, which leaves p and *every marked box insertion* unchanged (also the adjoint temporal fermion seam). Thus no mark uses a link crossing either plane. Split S into S_L,S_R. The native all-AP reflection kernel proof gives open operators A_L,A_R on the physical boundary Hilbert space, with half electric convolutions. The modified cut is exactly K^{1/2}J_eta K^{1/2}, by the native center spectator identity; J_eta commutes with K and the gauge projection. Thus the numerator is the Hilbert–Schmidt pairing Tr(A_R^* J_eta A_L) up to placing J_eta at the other boundary and reversing the right word. Cauchy–Schwarz bounds it by ||A_R||_HS ||A_L||_HS, with no required positivity of Z_eta. Each squared norm is the **untwisted** physical doubled-half numerator. The reflected doubled internal marks are distinct tiling boxes, of the same admissible type (scalar mass and squared-form tests). The *original* Eq(4) separately bounds these normalized squares by q^{2|S_R|} and q^{2|S_L|}. This proves (1), including the empty S. No full four-axis reflection positivity of a twisted or compressed law is asserted.

## 2. Signed restoration with arbitrary one of the eight actual twists

Apply (1) in the exact product expansion of the positive contact lift. Let G denote the native no-mark event (not the center group); write sp for exp(-c beta log beta) or smaller, uniformly times each fixed polynomial in N on this calendar. Then
```
  0 <= int W_eta L_lift - Z_eta
      <= Z_0[(1+2q)^M-1],
  int_{G^c} W_eta L_lift
      <= Z_0 M q (1+2q)^(M-1).                                      (2)
```
The first line uses the all-field L_lift>=|p| and expansion by nonempty subsets. For the second enforce a specified mark by replacing its own factor by Y_1 exactly, then expand all others and union bound under the positive contact lift; the sum of absolute normalized terms is <= q(1+2q)^(M-1). M<=exp(beta) and L^4>=beta² make both errors superpolynomial. In particular the lifted twisted partition is at most (1+sp) Z_0. Its own positivity and (2) imply Z_eta>=-sp Z_0; this does not give a relative approximation when Z_eta vanishes or is tiny.

Now use the actual R78 real polynomial exponential p_r. Its pointwise estimates are independent of W: p_r <= exp(sp) M_clip on all fields; on the no-mark event |p_r-p| <= sp p. These follow from R77 monotone scalar log and R78 Chebyshev compression, before any integration. Integrate with W_eta, applying (2) to the exceptional part and int W_eta L_lift <=(1+sp)Z_0 to the good part. We obtain the **unnormalized** absolute variation
```
  Z_0^{-1} int W_eta |p_r-p| <= sp,     Z_{r,eta}/Z_0 <= 1+sp.        (3)
```
Here Z_{r,eta}=int W_eta p_r>0. Likewise for a fixed polynomially bounded source-independent spectator and any fixed-degree compatible affine derivative of p_r-p with polynomial matrix norms, multiply by that spectator and use the *pointwise* good/comass Cauchy bounds of R77 Eq(14), R78 §2. The unnormalized error is sp times Z_0, and the extension to finite compatible analytic jets is the same finite Taylor substitution. Do not conclude a full normalized jet estimate divided by a small Z_eta or by an electric-sector weight. This is an actual eight-twist version of the local representative, not a pointwise positive signed law.

For the physical electric flux probabilities p_e=Tr(P_e T^N)/Tr(T^N) (native Eq(5)), p_e>0 and sum_e p_e=1, (3) gives Z_eta/Z_0>=-sp for every eta. Thus
```
  p_0-p_e = (1/4) sum_{eta:e·eta=1} Z_eta/Z_0 >= -sp,
  p_0 >= 1/8 - sp.                                                  (4)
```
No assertion of confinement, of strictly ordered sectors, or equality of the eight flux probabilities; only the vacuum-character thermal sector is largest up to the controlled error. This is nontrivial because a trace of a unitary times a positive thermal operator by itself does not imply a nonnegative character expectation.

## 3. The actual conditional normalization D has a paid reciprocal in mean

Apply (3) to the R122 thick held slabs and their good-wall Gd event (soft122.md 724ee64f637347fbb7223d05c8003d87faa4b7e5 and soft_review122.md e47a02a647c86f10da30f3bf9cb51ee7a6648f74). Choose center sheet at a cut strictly in an unheld cell, so no held-wall plaquette in Gd is twisted. Let Z_{r,eta}^+ = int W_eta p_r 1_Gd and epsilon=mu_r(Gd^c)<= C N^(4-4 kappa) with kappa=109845/64000 for untwisted eta=0 (R122). The gate is local to the held walls, and all eight compressed measures are positive. Only the untwisted probability bound is needed; no uniform *normalized* probability on any tiny twisted partition. Then
```
  Z_{r,0}^+ >= (1-epsilon)(1-sp)Z_0,
  0 < Z_{r,eta}^+ <= (1+sp) Z_0.
```
Fix the common adjoint wall histories omega, choose positive-curvature lifts as in R122, and integrate disjoint interiors. For the eta-twisted closure the final wall's fundamental lift is shifted by eta; equivalently the local relative bits d_j have the same cell weights k_j(d) but product d_j=eta. This identity holds by moving the central cut to the cell gluing via a center-valued Haar change; all adjoint matter and the held wall gate are unchanged since the cut stays away from internal walls. Independent site-center orbit counts and the common free winding factor are the same for each eta. Thus, with pi_j=k_j/sum_d k_j, define the unclosed positive adjoint wall law nu from the normalized sum of the eight twisted wall marginals, and D_eta=8 Pr_{prod pi}(prod d=eta). Then
```
   sum_eta D_eta = 8,
   E_nu D_0 = 8 Z_{r,0}^+ / sum_eta Z_{r,eta}^+,
   d mu_0^+(omega)/d nu(omega) = D_0/E_nu D_0,
   E_{mu_0^+} (1/D_0) = (sum_eta Z_{r,eta}^+) /(8 Z_{r,0}^+)
                     <= 1+O(epsilon+sp).                           (5)
```
D_0>0 because every true finite cell integral is positive. Consequently Pr_{mu_0^+}(D_0<=t) <= (1+O(epsilon+sp)) t for t>0. For every nonnegative Borel adjoint wall mark B, the same reweighting yields E_{mu_0^+}[B/D_0] = E_nu B /E_nu D_0. Thus one denominator in the exact eight-character identities is controlled in mean by an actual mixture of positive twisted laws, not an assumed pointwise lower bound on D_0. This complements the R123 sparse-anchor replica cancellation; it does **not** alone bound the winding curvature at o(W²), the second reciprocal moment, or the actual conditional mass moments under nu independently of their stated norm. No implication for tuned B08, full H3, D10, D06 or credit. The neutral adjoint source curvature remains the central open soft estimate.

Twist123.lean and verify_twist123.py check the finite normalization and group/expansion algebra, not the analytical reflection kernel or the original transfer. Independent source/scope review required.
