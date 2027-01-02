# Exact curvature-quadratic boundary pressure atoms via endpoint telescoping

Companion to ACTUAL_PRESSURE_FREE_START_AND_HALF_SPLIT.md. This replaces the possible local interpolation by an exact endpoint method; no new smallness condition k^2 delta is imposed. It is a gauge-invariant finite-source proof, not an all-depth normalized marked covariance or RP theorem.

## The actual local geometry

The pressure E=8 Tr sqrt(1-A), A=I-H^2/256, ||A||<=rho=511/512 uses the real admitted Wilson band from Operator/Series.Safe and actual native plaquette-to-band source (Phase/BaseState.wiel_ok, Lat.Frame.band). Expand E by the anchored terms e_{x,k}=-8 c_k tr_12(A^k)_{xx}, c_k>0. Their true native support radius is at most 2k+O(1), doubled on the fine gauge lattice by the literal hard-two links. All AP seam signs are scalar and unchanged by periodic local gauge transformations.

For k less than a fixed small fraction of the finite side, take a contractible fine coordinate box of radius C(k+1), centered at the physical odd root with enough extra links for all endpoint paths. Pick lexicographic root paths and their spanning tree, gauge transform actual U by those transports, and extend the site gauge to the rest of the torus arbitrarily. This is an honest gauge transform of the entire original admitted U, so its H and A remain in the exact Safe band. Compare against the full flat reference H_0 with the same AP seam; no globally interpolated field is used. On the local box, each tree-gauged fine forward link is the holonomy of the closed walk root->tail, link, head->root. Swapping adjacent coordinate steps fills this walk with at most C(k+1)^2 elementary fine plaquettes and expresses it as an ordered product of transported oriented plaquette matrices. All conjugating transports along these swaps remain inside the box. Negative links use reversed inverse products. All factors are original actual U transports. This is the exact noncommutative elementary plaquette/path-swap identity, not an Abelian area sum. Substituting the products into native two-edge links only doubles the factor count. The elementary physical fine plaquette is small individually on the true admitted support; no assumption on all tree-gauged links being near 1 is made.

For one transported oriented SU(2) plaquette P=a I+B with B=sum_j b_j i sigma_j, B=(P-P^{-1})/2, a real and a^2+sum b_j^2=1. On the individually admitted cap, a>=0, hence
a-1=-sum b_j^2/(1+a).
Conjugation and inversion preserve this statement, with the original transported physical skew curvature sign. On adjoint color space,
Ad_P(X)=a^2 X+a[B,X]-BXB.
Thus exactly
Ad_P-I=ad_B + R_P,
R_P(X)=-|b|^2 X+(a-1)[B,X]-BXB.
The remainder is a bilinear sum in b with bounded coefficient matrices. Equivalently Ad_P-I=sum_j b_j D_j(P) with bounded D_j; use this linear-factor form without discarding R_P. Both forms have all fixed derivatives bounded on a true individual small-plaquette chart (the denominator 1+a is bounded below). This is the literal physical skew field strength, not an alternative plaquette logarithm.

For an ordered product G=G_1...G_m, G_j=Ad_{P_j}, first telescope
G-I=sum_j G_{<j}(G_j-I).
Subtract sum_j ad_{B_j}. The exact remainder is
sum_j R_{P_j} + sum_{i<j} G_{<i}(G_i-I)(G_j-I).
The second expression follows from telescoping G_{<j}-I. Prefix products are orthogonal in the physical unit Pauli basis (or unitary in the fixed native symmetric-square basis); no accumulated norm growth with #faces. This gives both an exact single-curvature-factor representation and an exact leading generator sum plus two-curvature-factor remainder. This remains true even when the product itself is far from the identity due to accumulated curvature.

## Endpoint Wilson and pressure polynomial identities

Let Delta H=H(U)-H_0 following the actual gauge transform above. Wilson link terms are linear in the adjoint links and their inverses; same spin, same AP cut. Within the box the exact previous product representation gives Delta H=L_H+R_H, L_H linear in actual transported physical skew b, R_H with two explicit b factors. Also Delta H has a one-factor representation using the first telescope. All terms can be restricted to entries with at least one endpoint inside the relevant paths. The true flat H_0=A_spin,site tensor I_3 in color.

Set Delta A=A(U)-A0. The exact identity
Delta A=-(H_0 Delta H + Delta H H_0 + (Delta H)^2)/256
gives L_A=-(H_0 L_H+L_H H_0)/256 and R_A=Delta A-L_A with two explicit curvature factors, as well as an exact one-factor Delta A from Delta A=-(H(U)Delta H+Delta H H_0)/256. Every L_A term contains one adjoint infinitesimal generator (color trace zero). In the anchored trace its first-order contribution vanishes exactly:
tr_12 [(sum_{i=0}^{k-1} A0^i L_A A0^{k-1-i})]_{xx}=0,
because every other color factor is identity. This is independent of AP seam, which is color scalar.

The exact noncommutative endpoint telescope, after subtracting that linear term, is
A^k-A0^k - sum_i A0^i L_A A0^{k-1-i}
= sum_i A0^i R_A A0^{k-1-i}
 + sum_{1<=i<k} sum_{0<=j<i} A^j Delta A A0^{i-1-j} Delta A A0^{k-1-i}.
For k=1 the double sum is empty. No norm estimate along interpolated links is needed: the two endpoint bands ||A||,||A0||<=rho hold globally, and the anchored finite-range paths sample only the local box.

Hence, after subtracting its flat constant, the actual pressure atom is **exactly** a finite sum of two actual fine curvature fields at transported locations,
e_{x,k}(U)-e_{x,k}(1)=sum_{p,q,a,b} F_p^a F_q^b K^{ab}_{x,k;pq}(U),
where K includes the transport matrices to the common root and all orderings from the preceding identities; coincident p,q are allowed. This is a genuine local gauge-invariant two-mark source, with coefficients depending on the same actual U, not an independent Gaussian contraction. In a root-fixed gauge the F species can equivalently be kept as transported Pauli vectors. Undoing gauge fix gives the equivalent covariant contraction. The rank and norm estimates do not presume abelianization.

For a precise aggregate coefficient bound, label each of O((k+1)^4) fine links (and the associated local native hard-two links) and at most O((k+1)^2) face factors in its path fill. Sum of operator norms of one-factor Delta H coefficient matrices is O((k+1)^6); sum for R_H is O((k+1)^8) (pairs on a single path, not all edges). Each Wilson stencil block is fixed dimension with bounded operator norm. The corresponding one-factor Delta A bound is O((k+1)^6), and R_A bound is O((k+1)^12), using the product of two sums for (Delta H)^2. The first endpoint term therefore costs O(k rho^{k-1}(k+1)^12), the double telescope O(k^2 rho^{k-2}(k+1)^12). Block trace adds factor 12, and the pressure factor 8 c_k. Thus with a universal C on this actual local geometry
sum_{p,q,a,b} |K^{ab}_{x,k;pq}(U)| <= C c_k (k+1)^14 rho^{max(k-2,0)}.
Transport expansion into the original color coordinates uses only bounded 3x3 rotations; absorb constant per external curvature, not per path factor. This remains an endpoint estimate on every admitted field, including ones with nontrivial large local tree link products. No hidden norm of a partial path sum is used in place of the total.

For any fixed jet order n of the actual local coefficient on a smooth relative link chart with bounded n-jet inputs, product differentiation of A^j replaces at most n factors by derivatives, each controlled independently of volume by fixed Wilson stencil row/column sums. The remaining endpoint factors retain rho powers; there are O((k+1)^n) terms. Differentiation of each prefix transport or root/path transport of length O((k+1)^2) costs fixed polynomial powers of k per derivative (orthogonal undifferentiated factors); derivatives of (1+a)^-1 are bounded on the actual individual cap. Thus the same jet coefficient sums admit C_n c_k (k+1)^{C_n} rho_1^k for any fixed rho<rho_1<1 (after increasing C_n). This gives the true local source tariff at fixed differential order, not a statement that all actual measured external coordinate derivatives are bounded: apply it to the original supplied bounded chart inputs with their actual costs.

For k above the contractible fraction of the side, keep the original full pressure atoms. Their total sup norm is O(N^4 rho^{cN}); in the crossing collection O(N^3 sum_{k>=cN}(k+1)c_k rho^k). This is exponentially small for polynomial heat times. No need to impose k^2 delta small or truncate at delta^{-1/2}. It retains exactly the flat toron winding effect as a separate exponentially small piece.

## Implication for the actual missing boundary covariance

The boundary interpolation identity in ACTUAL_PRESSURE_FREE_START_AND_HALF_SPLIT now has an explicit actual source insertion: for contractible terms a sum of two literal transported fine strengths with bounded rooted coefficients of exponential k tariff. There are O(N^3(k+1)) crossing anchors, and their field-independent flat constants cancel identically in the connected covariance. Thus a same-law normalized bound for these true curvature-quadratic rooted insertions (with fixed physical external normalization and uniformly through the boundary interpolation) that contributes O(a^4) per anchored coefficient tariff would genuinely imply an O(t/N) pressure boundary effect for a=ell/N and t=O(log N). It is not enough to bound only an unmarked scalar pressure, one zero-read affine term, or separate two-strength products after dropping their U-dependent coefficient. That required genuine connected composite transfer is not proved here.

Clarification to the companion note: the half-normalized heat law preserves **an independently valid** finite-heat RP theorem. The original variable-pairing donor RP proof and its compiled ExactTop cannot simply be imported into the current fixed adjoint pairing (the current formal port explicitly leaves that gate false). The constant-pair heat scalar accretivity proves pointwise positive vacuum and finite normalization, not RP. The half-split algebra and endpoint inserted covariance hold regardless of that unresolved gate; a genuine fixed-pair RP proof is separately necessary for this route.
