# Actual local high Green in all subcritical adaptive boxes modulo finite-rank contamination

Extends the fully reviewed sharp local UV pressure + actual adaptive high Green theorem (previous b>1 exact unmodified) to every 0<b<2, with an unavoidable here explicit arbitrary high-amplitude finite/subphysical rank correction. This is not a thermal rank witness theorem for b≤1; finite-rank contamination may still destabilize actual local chart. All mass sources deterministic, no adaptive profile.

Fix raw boxes R size M≈a^-b, deterministic finite shifted catalogue count O(a^{-(4−b)}) covering translated boxes (comparable enlargements allowed). Original residual m=aρ, optional actual native low projection P rank n_N residual-subpower, Q=1−P, high absolute c≥c_0m (fixed positive c_0, contour separate if used). Actual K_H=Q K_m Q normal, ||K_H||≤C/m. For true native D_H^-1 bridge need ||mK_H||≤κ<1, supplied by high c≥c_0m fixed (any c_0>0 gives κ<1 late). Let C=P_R K_H P_R.

Choose 0<ε<min(b/4,b(1−c0)/4) with actual profile bootstrap c0<1, and t'=a^(b/2−ε) so t'^2 M≈a^-2ε≫log1/a. Reviewed sharp local quadratic UV pressure proof applies for ALL 0<b<2 (its original b>1 restriction belonged to later Green nuclear bridge, not mass/profile proof); complex outer radius t' a^-δ remains inside strict bootstrap. Then on true original unweighted law and simultaneously over deterministic catalogue except physical-rapid event, true accretive compressed determinant gives
Tr log(I+t'^2 K_R†K_R)≤(C_nat+η)t'^2 M,
Tr log(I+2t' m P_R |K_m|² P_R)≤(C_nat+η)t'^2 M
for each fixed η>0, with K_R=P_R K_m P_R. Both use same actual pressure upper and exact positive determinant Gram lower (separate Markov each). Separately smaller t0=(Q_N M)^−1/2 has original deterministic profile pressure O(1). Hence simultaneously
Tr log(I+t0² K_R†K_R)≤C_b log1/a,
Tr log(I+2t0 m P_R |K_m|² P_R)≤C_b log1/a
outside physical-rapid event, choose threshold C_b>4(4−b) with margin as adaptive local trace cap. No assumed global inverse rank. All same original positive law; fixed old read exceptional weights via subphysical sup.

## 1. Three-way actual high compression SVD; huge singular component rank cap

Choose b/2<d<b−2ε (possible ε<b/4). Each singular value s≥a^-d of K_R costs log(1+t0²a^-2d)≥(2d−b−o1)log1/a in smaller profile logdet; hence at most fixed K_b,d of these simultaneously in every catalogue R. Since C−K_R rank≤n_N by actual P, rank singular C≥a^-d≤K_b,d+n_N by singular interlacing (shift threshold index, no logcost needed). Also larger profile logdet for C differs from K_R by at most n_N log(1+t'^2/m²)=o(t'^2 M). Thus
Tr log(I+t'^2 C†C)≤(C_nat+η+o1)t'^2 M.
Split actual SVD C=C_s+C_mid+C_h:
s≤δ/t' (fixed small δ) gives ||C_s||HS²/M≤(C_nat+η+o)/(1−δ²/2);
δ/t'<s<a^-d gives rank ≤C_δ t'^2 M, hence ||C_mid||₁/M≤C_δ t'^2 a^-d→0;
s≥a^-d gives rank C_h≤K_b,d+n_N, but no norm smallness asserted. This is true actual compression spectral algebra, no spurious HS implication from logdet.

## 2. Exact cross polarization ignores huge rank without bounding its nuclear norm

Use U13 polynomial regular Green G=(1−D)D† h(D†D), h fixed real polynomial chosen with h(0)=0 by approximating smooth regular inverse cutoff divided by x. This makes global G† K_H = h(A)(1−A) D D_m^-1 Q uniformly bounded and differs from h(A)(1−A) by O_h(m) plus removed rank n_N: actual |D D_m^-1−I|≤C m/(m+c), h(c²)=O_h(c²). No need r≫m. The fixed polynomial diagonal local trace compares to free in every adaptive box at arbitrarily small fixed mean tolerance by actual source65 factorial weak-hull fraction (choose finite hull after h, then N), same as accepted b>1 proof. Free integrability in 4D lets ||G||² trace density and Re Tr G†K_H approximate C_nat arbitrarily well.

Take core R0 with buffer width L_buffer=K log1/a, still negligible fraction of raw side. IMPORTANT use G_R=P_R G P_R0 (core on RIGHT, opposite orientation also works for lower trace but not the next op bound). Then
||G_R† C||=||P_R0 G† P_R K_H P_R|| ≤||G†K_H|| + ||P_R0 G†(I−P_R)|| ||K_H|| ≤C_h+o(1)
by exponential G locality and buffer K large, true r~m. Also ||G_R||HS²≤(C_nat+O(η))M, and Re Tr G_R† C≥(C_nat−O(η))M by same local cross trace identity (outer P_R replacement error ≤CM e^-cL_buffer/m=o(M), removed rank n_N/M negligible). The intermediate SVD part cross ≤||G_R||op||C_mid||₁=o(M). Huge SVD part is C_h=C V_h with right singular projection V_h, so
|Tr G_R† C_h|=|Tr V_h G_R† C V_h|≤rank(V_h)||G_R†C||=O(K_b,d+n_N)=o(M).
No huge nuclear bound used. Therefore polarization exactly yields
||C_s−G_R||HS²/M≤Cη+Cδ²+o(1).
Local anchor average squared of C_s−G_R bounded by this via finite-overlap exponential anchor weights, intermediate nuclear local-entry average o(1) by SVD and orthogonal spatial Cauchy. Smooth G local kernels match literal free regular K on good hulls, free omitted low tail small at fixed local tolerance. Ignore C_h as explicit finite/subphysical rank correction, not a small kernel. Local core buffer removes contributions outside R by exponential taper and ||K_H||≤C/m. Thus for every fixed finite pulse-pattern anchor tolerance and desired fraction, all but that fraction of core anchors have local K_H kernel near free AFTER subtracting a single actual box-supported matrix C_h of rank≤K_b,d+n_N.

## 3. Native high D^-1 correction also decomposes as small nuclear plus fixed rank, all b>0

Exact D_H^-1=Q+K_H+mK_H²(I−mK_H)^−1. For b>1 prior bound nuclear correction ≤C/m=o(M) suffices. For all b, factor compressed correction
B_R=P_R m K_H²(I−mK_H)^−1 P_R=A_R^{1/2} V A_R^{1/2},
A_R=m P_R |K_H|² P_R≥0, ||V||≤C.
Proof: on native high, K_H normal, polar U commutes |K_H| and (I−mK_H)^−1; middle U²(I−mK_H)^−1 bounded by (1−κ)^−1. Set T=√m |K_H|P_R, T†T=A_R; use T polar isometry to obtain V. No claim B_R Hermitian. A_R≤m P_R |K_m|²P_R, so Loewner logdet monotone under both true linear profile bounds above.

Each eigenvalue λ≥a^-d of A_R costs log(1+2t0 a^-d)≥(d−b/2−o1)log1/a by smaller profile; high eigenprojection J_h rank≤fixed K'_b,d. Split A_R=A_reg+A_h, with A_reg eigenvalues<a^-d. For λ≤1/t', log(1+2t'λ)≥c t'λ gives total λ≤C t'M from larger profile. For remaining 1/t'<λ<a^-d, count ≤C t'^2 M and sum≤C t'^2 a^-d M=o(M). Hence Tr A_reg=o(M). Since ranges orthogonal, A_R^{1/2}=A_reg^{1/2}+A_h^{1/2}. The regular-regular product A_reg^{1/2} V A_reg^{1/2} has nuclear≤C Tr A_reg=o(M); remaining terms containing a huge factor have total rank≤2 rank J_h (group by huge left plus regular left/huge right). Thus B_R=small nuclear+arbitrary fixed-rank huge. Subtract also P_R P P_R if needed from Q−I, rank≤n_N (or its nuclear o(M)). Same anchor local-entry average gives negligible regular correction. Combined §§1–2: actual local native high D_H^-1 kernels near literal free D^-1 for most anchors in every adaptive subcritical box AFTER subtracting ONE explicit box-supported correction of rank≤K_b,d+2K'_b,d+2n_N. If P dimension fixed then rank fixed. If residual-subpower n_N, rank residual-subpower. Its norm may be physical huge; no pointwise/free comparison claimed before subtraction.

Scope: all 0<b<2, genuine sharp local UV/profile source and fixed-hull weak-face source, actual near-mass P of fixed/slow rank and high gap c_0m. For b>1 previous U13 theorem stronger (no need contamination) using t'^2/r→0 and C/mM→0. For b≤1 this is a rank reduction of remaining Green obstruction, NOT sufficient for thermal finite-type rank chart: arbitrary huge finite-rank local Green can change pulse Feshbach and Neumann radius. Need genuine pulse annihilation or extended high/low chart, no generic claim that finite rank irrelevant to local kernel. No full U1/score.
