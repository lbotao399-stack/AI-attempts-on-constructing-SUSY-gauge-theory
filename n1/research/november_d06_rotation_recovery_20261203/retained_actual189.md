# R189: the raw straight skeleton predicts no scalar in the actual dense-heat law

D06 Issue #300 / evidence PR #303, original Wilson–Majorana. Input a4ae70fd046be50e91ca5a23f6d37411dbb0db38; human operator Renko6626, native Dot root. This is the **common ternary subcalendar** of R75 and the R189 growing-volume strict subpole, not arbitrary torus periods, not tuned and not a new G obstruction.

Inputs: R75 [coarse skeleton](coarse_skeleton_scalar_projection.md) 304cb3abc3b587c62905e1ecbce1c529839db0b7 (1), (4); R134 [clip](clip_entropy134.md) 910b34a068585baa255d1135b4571d86ac7204f4 §§1–3; R187 [strict gauge seams](strict_subpole_gauge_seams187.md) 2918735a797e60c7b6371945bb8c424b8a8e0001 and #541 strict all-period input; R188 [marked heat seams](marked_heat_seams188.md) 38868a454a3161bfd8617d157abf3e84683568b0 §§1,3. R189 [long scalar angular contrast](long_scalar_angular189.md). Fix N=36·3^(2n), P=3^n, a=P/N, β=4 log N, and a stipulated homogeneous mass in the common strict interval −b/β≤m≤0 (or average separately centered estimates). Let F_ℓ be the **entire** raw straight fundamental link-product sigma-field at fine spacing ℓ=3^floor(θn), 0<θ<1. Retain its original path order, all directions, and wrapped edges.

Let μ_c be the actual short-read positive law used by R157/R189, and q_x the rooted real R134 mass reader; use the same overall mass sign on both endpoints. Its complete finite read lies within O(β² log β) of x, so it itself is an allowed bounded spectator with one anchor in R75 (1), which permits an O(β³) read. It is not necessary to rederive a coupling for its entire polynomial or identify q_x pointwise with the R75 inverse approximation. R75 bounds the signed expectation of q_x[H−ΛH] for **every** bounded Borel H of the whole skeleton by sup‖H‖ sup‖q_x‖ times a superpolynomial error uniformly in x. It also bounds the same expression for the spectator 1. The relevant normalized signed original seam law and μ_c are superpolynomially close in L¹ by the base-law comparisons in R187 and R188 (or their intersection-good argument if cutoffs differ); any necessary AP seam relocation is paid before applying the bound to bounded gauge functions. Thus, with x uniform and all H in the actual sigma-field,
```
   |E_c[(q_x−E_c q_x)H]| ≤ sp · ||H||∞ .
```
This holds without interpreting signed integration as conditional probability; only the final conditioning is under μ_c. L¹ duality, then boundedness of the conditional mean (Cauchy or ‖f‖²₂≤‖f‖∞‖f‖₁), gives ‖P_F(q_x−E_c q_x)‖₂=sp, where P_F is the actual μ_c conditional projector. Sum over sites only **after** this bound: the normalized Fourier carrier q_p=N^-2 Σ_x exp(iap·x)(q_x−E_c q_x) has ‖P_F q_p‖₂=sp uniformly, costing at most N². There is no single Haar-ball pivot construction avoiding the reads of all smeared sites simultaneously.

Consequently for v_p=H_t q_p with the actual same-law dense heat,
```
   C_t(p) = 〈(I−P_F)q_p,(I−P_F)v_p〉 + sp
```
uniformly in p and t, since heat is an L² contraction and the omitted term is the product of the projected slots. This is a transfer of the already small **static prediction** to the actual heat law and one-sided pairing. It does not establish that P_F and H_t commute, that the evolved reader is invisible itself, or that the interior covariance decays.

**Sufficient next positive estimate, not proved.** For t at the R189 endpoint, E_A(v_p)≤C M_m/t=O(a^(11/5) polyβ). It would suffice to prove, only for these bounded v_p (or with the corresponding weighted mean-square band estimate),
```
    ||(I−P_F) v_p||² ≤ C a^(−7/5+ξ) E_A(v_p) + sp,     fixed ξ>0 .
```
By Cauchy and (1), this yields |C_t(p)|≤a^(2/5+ξ/2) polyβ, which pays a^-2 K^8. The bound would be a **reverse** slow-prediction estimate. Smallness of the static P_F q_p alone gives no information on it, even with much longer heat. R76 rules out one uniform flat cell-scale Hessian strategy, not this conditional slow-mode statement. R79's auxiliary parallel-block Poisson estimate uses different masks/law and does not supply it. R161's distinct energy-dual comparator alternative remains conditional. No new score or physically tuned proof.
