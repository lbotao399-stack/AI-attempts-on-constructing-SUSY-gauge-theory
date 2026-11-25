-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonFaceResponse
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson MeasureTheory Finset

private theorem chord_product (G : Gauge) {A : ℕ} (f : Fin A → G.El) :
    G.chord (List.ofFn f).prod ≤ ∑ i, G.chord (f i) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.sum_univ_succ]
    exact (G.chord_triangle (f 0) (List.ofFn (fun i : Fin A => f i.succ)).prod).trans
      (add_le_add le_rfl (ih (fun i : Fin A => f i.succ)))

/-- A filled Wilson word can use either orientation, any parallel transports
    and repeated plaquettes. Its order of multiplication is preserved. -/
theorem filled_wilson_loop_bound {G : Gauge} {n : Side} (β : ℝ) (A : ℕ)
    (p : Fin A → Face (Per n)) (rev : Fin A → Bool) (transport : Fin A → Config G n → G.El)
    (W : Config G n → G.El) (continuous : Continuous W)
    (fill : ∀ U, W U = (List.ofFn (fun i => transport i U *
      (if rev i then (faceValue U (p i))⁻¹ else faceValue U (p i)) * (transport i U)⁻¹)).prod)
    (q : Face (Per n)) :
    (∫ U, G.price (W U) ∂law G n β) ≤ (A:ℝ)^2*(∫ U, G.price (faceValue U q) ∂law G n β) ∧
    ∀ δ : ℝ, 0<δ → (law G n β).real {U | δ≤G.chord (W U)} ≤
      (2*(A:ℝ)^2/δ^2)*(∫ U, G.price (faceValue U q) ∂law G n β) := by
  let e (i : Fin A) (U : Config G n) := G.price (faceValue U (p i))
  have cont (i) : Continuous (e i) := G.continuous_price.comp (continuous_travel ..)
  have wi := continuous_integrable β (G.continuous_price.comp continuous)
  have inter (U) : G.price (W U) ≤ A * ∑ i, e i U := by
    let f i := transport i U * (if rev i then (faceValue U (p i))⁻¹ else faceValue U (p i)) * (transport i U)⁻¹
    have ch (i) : G.chord (f i) = G.chord (faceValue U (p i)) := by
      simp only [f,G.chord_conj]; split <;> simp
    have base := chord_product G f
    rw [← fill U] at base
    have upper := (pow_le_pow_left₀ (G.chord_nonneg _) base 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => G.chord (f i)))
    simp_rw [ch,G.chord_price] at upper
    simp only [card_univ,Fintype.card_fin,← mul_sum] at upper
    change G.price (W U) ≤ (A:ℝ)*∑ i, G.price (faceValue U (p i))
    linarith
  have value (i) : (∫ U, e i U ∂law G n β) = ∫ U, G.price (faceValue U q) ∂law G n β := by
    unfold e; rw [wilson_mean_single_face,wilson_mean_single_face]
  have mean : (∫ U, G.price (W U) ∂law G n β) ≤ (A:ℝ)^2*(∫ U, G.price (faceValue U q) ∂law G n β) := by
    have h := integral_mono wi ((integrable_finsetSum _ (fun i _ => continuous_integrable β (cont i))).const_mul (A:ℝ)) inter
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => continuous_integrable β (cont i))] at h
    simpa only [Function.comp_apply,value,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc] using h
  refine ⟨mean,fun δ hd => ?_⟩
  have marks := mul_meas_ge_le_integral_of_nonneg (μ:=law G n β)
    (Filter.Eventually.of_forall (fun U => (G.price_range (W U)).1)) wi (δ^2/2)
  have same : {U | δ^2/2≤G.price (W U)} = {U | δ≤G.chord (W U)} := by
    ext U
    change δ^2/2≤G.price (W U) ↔ δ≤G.chord (W U)
    rw [show G.price (W U) = (G.chord (W U))^2/2 by linarith [G.chord_price (W U)],
      div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
    exact pow_le_pow_iff_left₀ hd.le (G.chord_nonneg _) (by decide)
  rw [same] at marks
  calc
    _ ≤ ((A:ℝ)^2*(∫ U, G.price (faceValue U q) ∂law G n β))/(δ^2/2) :=
      (le_div_iff₀' (by positivity)).mpr (marks.trans mean)
    _ = _ := by ring

end OctoberRecovery
#print axioms OctoberRecovery.filled_wilson_loop_bound
