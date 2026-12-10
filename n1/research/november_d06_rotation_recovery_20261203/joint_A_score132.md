# R132 supplementary structural candidate: joint genuine A-score removes the apparent cubic plus Majorana tangent sector

D06 Issue #300 / evidence PR #303, original Wilson–Majorana; human operator Renko6626, native Dot Astra author `r132_fermion_review` of this **separate** algebraic supplement, distinct AI cross-review requested. Input 7fd7faa32a628a5b95cb378f9ede2b83860b1867; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Same strict inner subpole, even all-AP, β=4 log N, original normalized signed functional, no Codex. This is a new exact joint score substitution, not independent review of my own result. It simplifies the actual residual after original R129 score. The previously established W³ bound of isolated terms still applies. It does not deliver W^{3+γ}; a new G or scientific grade is not proposed.

## 1. Actual combined residual and contact identity

Use R129 ward_link_eom129.md 3aa553bd9eeb47eeb166b3c7ba95a1879f79b658 (1)–(3), R128 gauge and force proof ward_gauge128.md 55de38e35ac8f1ea633fcd4afc45dbee282cc203 (1)–(4), R131 ward_magnetic_cut131.md 1c7b2049a32e605957a13d2730f7aa971806118b §4 and R130 ward_middle130.md b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f (7), plus the same-round exact literal source split (1) in ward_fermion_cut132.md. Work **before** the additional R130 B-score decomposition, i.e. use the R129 pure-gauge current K_{μτ} and full R129 nondivergent residual Cτ/(2g²)+V^{f,rem}_τ. Do not add the following to the already-subtracted R130 B evolution without undoing that rearrangement.

For spatial stored link e=(x,i), denote by Y_i=A_{τi}^a X_{e,a} the actual real gauge tangent of the two-leaf A. Its vector coefficient is original compact curvature, not a phase or approximate gauge variation; it acts on the original gauge variable alone. Put
```
G_i = Y_i S_W^sp/g²,
L_i^temp = Y_i S_W^temp/g²,
F_i = Y_i S_f,
a_i^-=(I+τ_i^-)/2,
E_i^A = G_i + L_i^temp + F_i − div_e A_{τi},
m_ij=<f_ij,T_τ f_ij>,  u_τi=|f_τi|².
```
The full weighted vector field for arbitrary periodic real site test ε is `Σ_(x,i spatial) (ε_x+ε_(x+i))/2 · Y_i`. Its Haar divergence is exactly the weighted same raw link divergence because ε is deterministic. Compact Haar–Berezin IBP with the original action gives
```
< Σ_x ε_x Σ_i a_i^- E_i^A · O >
 = < Σ_(x,i) (ε_x+ε_(x+i))/2 · Y_i O >.
```
This includes the true coefficient and contact read of every original O (no Pf division), and in particular the score has zero mean. The spectator derivative vanishes for disjoint read slabs of a centered fixed local score. Exactly as R129 §1, geometric real reflection yields the positive separated reflected-square of the genuine all-AP padded open kernel; its zero value implies the kernel is null on positive support. **Only there** can this score be omitted. Its overlapping displaced-source contacts are not zero in general and remain the displayed actual IBP right side; no pointwise vanishing of E_i^A or statement that the old cubic is a bare divergence.

## 2. Exact site-current replacement and signs

R131's literal identity is
```
Cτ/(2g²)= g^-2 Σ_(k,i spatial) Δ_k^- <T_k Aτi,f_ki>
          + Σ_i G_i − (1/(2g²)) Δτ^- Σ_(i<j spatial) m_ij .
```
R132's actual V^{f,rem} (its full quadratic with both endpoint tests) is
```
V^{f,rem}_τ = Σ_i a_i^- F_i + R_cross,τ ,
R_cross(ε)= λ^T C_ch {ε,[∇τ,H_sp]} λ/4,
```
with the literal complete R132 temporal-spanning source, not one chronological placement. The backward endpoint average follows from the deterministic edge profile and exact two-end derivative in R132 §2; it is not a temporal average. Then the exact joint force/score identity is
```
G_i + a_i^- F_i
 = a_i^- E_i^A + (Δ_i^-/2) G_i
    + a_i^- div_e Aτi − a_i^- L_i^temp .
```
Here the spatial average discrepancy **is a half-divergence**: I−a_i^-=Δ_i^-/2. It would be wrong to identify G_i already with a_i^- G_i in the original nondivergence.

The two remaining coefficients are true time differences. As in R129 §3, L_e=(T_i^g+T_i^{g,*}−2)A/4, with shifted own-link contractions zero, so div_e L_e=−div_e A/2. The independently computed Haar coefficient there is div_e L_e=+(3/8) Δτ^- Tr_f Pτi. Thus
```
div_e Aτi = −(3/4) Δτ^- Tr_f Pτi.
```
The exact temporal-only Wilson force is X_e S_W^temp=−2 Bτi (both original temporal leaves). Therefore
```
−L_i^temp= 2<Aτi,Bτi>/g²
          = (|E_i^+|²−|E_i^-|²)/(2g²)
          = (1/(2g²)) Δτ^- u_τi,
```
by original norm-preserving transport and A=(E++E−)/2, B=(E+−E−)/2. Both signs are crucial.

Combining yields the actual identity
```
 Cτ/(2g²) + V^{f,rem}_τ
 = Σ_i a_i^- E_i^A + Σ_(k spatial) Δ_k^- J_k^A
     + Δτ^- Jτ^A + R_cross,τ,
 J_k^A = g^-2 Σ_(i spatial) <T_k Aτi,f_ki> + G_k/2 ,
 Jτ^A = −(1/(2g²)) Σ_(i<j spatial) m_ij
           + (1/(2g²)) Σ_i a_i^- u_τi
           − (3/4) Σ_i a_i^- Tr_f Pτi .
```
All fixed shifted endpoint choices are exactly the ones in R131 and R129. This is a cancellation of the **complete joint** force-and-Majorana part into a genuine score and currents; the surviving nondivergent literal fermionic piece is R_cross only. The old +32 gauge cubic fixture is consistent: the score is not a periodic bare divergence.

As a useful further accounting, the earlier R129 temporal diagonal J^new_{ττ} (pure gauge addition to T^g, before R130 B-score) is R130 Eq.(7):
`−Σ_i u_τi/2 + Σ_(i<j) m_ij/2`.
Its H^L_{ττ} is +(3/8) Σ_i a_i^- Tr_f Pτi. The new Jτ^A cancels **all** two-time magnetic m in that combined temporal current and leaves
```
K'_{ττ}=T^g_{ττ}
      + (1/(2g²)) Σ_i (a_i^-−I) u_τi
      −(3/8) Σ_i a_i^- Tr_f Pτi.
```
This is almost the original gauge+Haar stress, not an independent gain in its unknown low-energy angular component. It avoids repeated pursuit of the separated Cτ and A tangent as independent infrared debt. No claim that R_cross is small at all bounded h beyond the R132 actual W³ (nor that the physical low even gauge source is bounded separately stronger).

## 3. Scope of what is paid and what is not paid

Use the R129/R116 separated null-kernel argument only for the genuine local E^A score above with original read support and all displaced contacts. In the R127 physical positive norm, project the full site identity to actual τ-odd parity, as R130 required; reflect whole backward differences (equivalently take the corresponding even midpoint current for the time difference). The spatial J_k^A consists of fixed polynomial spatial marks times a **single actual electric ratio at its original cut**, exactly the R130 §§1–2 and R131 §4 already paid hard class. Since the τ-odd derivative of spatial current admits the same complete real compatible odd source and R126 cumulative hard-to-DC bound, its external spatial multiplier gives W² times W³ in squared norm, i.e. O(polyβ W⁵). For the temporal Jτ^A even current, R131's true two-time m hard W³ and R115/R130 actual u and trace hard bounds give the genuine bounded-h oscillator estimate ∫h² dD ≤polyβ W³; the real external Δτ annihilates ties and with K_W≤CW²/(W²+h²) costs W³ (on h≥W^α gives W^{5−2α}). The same accounting can be carried out using K'ττ, which includes the original pure-gauge/trace hard budget. The small spatial difference in K'ττ obtains an extra W² by external multiplier. This does not settle the low h~W band of K'ττ: the temporal current can still saturate W³. R_cross's actual hard/all-clock/strict DC W³ follows from the same-round proof with **A omitted**, each independently compatible complete block plus the literal differentiated reverse V. Neither a generic full rotation theorem nor any new physical power follows by removing the null score. The new simplification keeps the true interacting source and contacts and shows where the low-energy problem genuinely resides.

Exact checker `verify_joint_A_score132.py` checks actual rational noncommuting SU(2) two-leaf Haar divergence, independently differentiated spatial Wilson force and temporal force sign, arbitrary literal fermion coefficient endpoint averaging and complete site identity, and nonconstant test telescoping. The latter arbitrary-coefficient check is finite algebra, not simulation or an extra proof of the original source transfer. Distinct cross-review requested.

Author actually ran the final optimized exact script `python -I -B r132_research/verify_joint_A_score132.py`, exit 0. Authentic original fixture replay passed 972 four-clover leaves, 5,832 directed Wilson force derivatives, 1,944 genuine cube/Bianchi and chord guards, 324 full E14 gauge identities, 1,944 additional endpoint certificates. New checks: **5 immutable input pins, 243 actual local A-divergence and temporal-force pairs, 81 joint gauge + arbitrary fermion site identities and exact older temporal current cancellations, 60 nonconstant endpoint-average/telescope checks.**
