# Exact full scalar N12 first differential matrix, with actual normalized moving comparison and explicit survivor (Dec29)

This strengthens the prior exact N12 rank theorem. Every one of the 23 classical scalar Hδ classes in this N12 sector has a basis representative built from B,S,J_i and translations. For each basis element its entire formal D1 action modulo δ is now exact over Q. The same basis-word actual separated sources have the same first obstruction matrix in relative original α units, conditional on the actual First/Product/Scale hypotheses. A particularly simple surviving leading word is specified, with an exact moving physical cycle through N≤12. This is not a blanket fixed-cochain Q1 comparison, absolute normalization or higher-loop physical map.

## 1. Explicit basis and exact matrix

Conventions as in N12 rank proof: B=b·b, S=c_1·c_2, J=J1=c_1·b, C=p2J1−p1J2, D1B=2C,D1J=p1S,D1S=0. Every entry below is projected to opposite-spin scalar by Π. Write T_ab=p1^a p2^b T, and omit 00. Products are in the listed order (odd J signs are not discarded).

Classical Hδ bases, sorted by (h,r):
(6,0): B B B.
(4,0): B_02 B_20.
(5,1): B B J_01.
(3,1): B_02 J_21 ; B_03 J_20.
(2,2): B_03 S_30 ; J_02 J_22.
(4,2): B B_01 S_10.
(1,3): J_03 S_31 ; J_04 S_30.
(3,3): B J_01 S_11 ; B J_02 S_10 ; B_01 J S_11 ; B_01 J_01 S_10 ; J J_01 J_02.
(0,4): S_04 S_40.
(2,4): B S_02 S_20 ; B_01 S_01 S_20 ; B_02 S S_20 ; J J_01 S_12 ; J J_02 S_11 ; J J_03 S_10.
(1,5): J_01 S_01 S_21.
Basis dimensions sum 23; all other h,r Hδ zero from the previous exact Hodge proof. Exact independence modulo δ spans and exact source δ closure/raising checked. Thus no untested scalar cohomology source class remains in the N12 block.

The following are ordered **columns** of the matrix D1 from each (h,r) to (h−1,r+1), in the displayed target basis:
(6,0): (12).
(4,0): (16,0).
(5,1): (0).
(3,1): (0,0); (1,−15).
(2,2): (0,5/2); (0,1/6).
(4,2): (0,3,−3,3,0).
(1,3): (−1/4); (0).
(3,3):
  (−1/4,−1/2,−1/2,2/5,1,−2/3);
  (−1/2,−1,−1,−4/5,−2,−4/3);
  (−1/4,−1/2,0,−2/5,−1,2/3);
  (1/4,1/2,1,2/5,1,2);
  (−1/2,−1,−1/2,0,−3,−1).
(0,4): zero (target empty).
(2,4): (−32/5); (8/5); (16/5); (−1); (2/5); (−6/5).
(1,5): zero (target empty).

The checker computes every literal formal derivation output polynomial and solves against the complete exact δ boundary span in each target plus the stated target basis. Modular pivots select square rows only; all elimination and dependent reconstruction is over Q, and every residual polynomial is verified identically in the complete monomial universe. Independent exact arithmetic checks D1²=0, total rank11, and the explicit survivor below. The independent raw primary Q1 checker previously gave exact ranks4/1 on the central arrows; this full matrix proof uses formal induced D1 by quantum-product derivation, not raw Q1 on coincident products. All exact runs EXIT0 (full matrix original source run, separate exact small matrix verification; combined reproducible checker assembles both).

## 2. Actual first obstruction on every moving basis source

Original First blob 7e2782608c928f42c08c2967ecef9a8501b63f94 §§2–4,(5),(6), Product blob c149eb433c5be3426445a436f9a94a9a0183cce2 §1, Scale #1103 blob a8e936ba958e9a57c6089f5ed8b5c42708b9c89d: T_l/(−ζ_l)→δ, T_l B=γ_l C, T_l J_i=α_l p_iS, T_l S=0, γ_l/α_l→2, α_l/ζ_l→0 and |α_l| bounded below by original M^−4ε scale. For each classical basis word A, take A_l as exactly the same finite ordered list made with the actual separated products and translations and bounded spin projection. It has A_l→A and T_l A_l/α_l→D1 A as an ordinary polynomial, by original product variation including the finite number of o(α_l) errors. This applies to all 23 source words, not only the eleven rank-witness outputs. Let the exact rational polynomial identity D1 A=Σ_j m_{jA}A'_j+δ W_A be the output decomposition in §1. Lift W_A by any bounded actual tree-field coordinate W_{A,l}→W_A. Then
   A_l^new=A_l+(α_l/ζ_l) W_{A,l},
   T_l A_l^new/α_l−Σ_j m_{jA}A'_{j,l}→0.
Here the plus sign cancels δW_A because T_l/(−ζ_l)→δ. The source correction tends zero, and all target lifts are the prescribed operation-defined moving basis words. This proves a complete relative first-obstruction comparison in the chosen moving source section, after exact ordinary boundary correction. It does not identify fixed raw colliding field coordinates or infer physical Q2 from the small matrix.

## 3. Explicit survivor and exact actual moving representative

Let P1,P2,P3,...,P6 denote the six (2,4) basis classes in §1. Then take
  P=P1+2P3
   = Π[B(p2²S)(p1²S)+2(p2²B)S(p1²S)].
The outgoing row gives D1[P]=0 since −32/5+2·16/5=0. The exact incoming rank4 rises to rank5 with [P] adjoined, so P is the sole nonzero E2 class at h2,r4. All higher formal d vanish since neighboring r3/r5 E2 empty. This is a particularly simple leading relative representative, not a full raw corrected formal word.

Take its actual operation-defined moving source corrected as in §2 by the ordinary δ primitive; then T_l P_l^new=o(|α_l|) in the top N12 grade. The previous exact full scalar rank theorem shows the outgoing image is spanned by the independent moving columns selected there, whose normalized limits (tree columns divided by −ζ_l, first columns divided by α_l) are independent. Their finite inverse on the image has a uniformly bounded norm in those scaled column coordinates. Therefore the residual o(|α_l|) can be removed by a source change o(1): expand it in the scaled image basis with coefficients o(|α_l|), divide by the respective nonzero scalars (|ζ_l|≫|α_l|), and subtract those multiples of the bounded source vectors. The resulting actual associated exact cycle tends P. The independent incoming normalized columns have limiting span δ boundaries plus the formal D1 image (by saturation), which does not contain P, so the cycle remains nonboundary in that grade. Finally correct the only lower output at N8,r1 using the already proved diagonal acyclicity there to obtain the full directed exact q-cycle through own N12 cutoff. No assertion of absence of higher-filtration incoming NP primitive.

In particular the physical leading word is an actual bounded moving source with this explicitly known relative normalization and correction, rather than an inferred rank-only representative. Absolute higher physical coefficients, the full ring and ξ remain open; no score.
