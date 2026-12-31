import TargetReconstruction.Rotation.TailBox

/-! Cancellation of symmetric constant tensors and a quantitative bound for the flux. -/

namespace TargetReconstruction.Rotation.Tail
open Matrix Complex MeasureTheory Paper
noncomputable section

abbrev Tensor := Fin 4 → Fin 4 → Space → ℂ
def moment (F : Tensor) (ρ σ μ : Fin 4) (p : Space) : ℂ :=
  (p ρ : ℂ) * F μ σ p - (p σ : ℂ) * F μ ρ p

private def bias (c : Fin 4 → Fin 4 → ℂ) (ρ σ : Fin 4) (r : ℝ) (μ : Fin 4) : ℂ :=
  (if μ = ρ then 2 * (r : ℂ) * c μ σ else 0) -
  (if μ = σ then 2 * (r : ℂ) * c μ ρ else 0)

private lemma face_diff (μ ν : Fin 4) (r : ℝ) (z : Coord) (v : ℂ) :
    ((face μ r z ν : ℂ) - (face μ (-r) z ν : ℂ)) * v =
      if μ = ν then 2 * (r : ℂ) * v else 0 := by
  split
  · subst ν
    rw [normal, normal, Complex.ofReal_neg]
    ring
  · rename_i h
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    simp

private lemma bias_eq (F : Tensor) (c : Fin 4 → Fin 4 → ℂ) (ρ σ μ : Fin 4)
    (r : ℝ) (z : Coord) :
    jump (moment F ρ σ) μ r z - bias c ρ σ r μ =
    jump (moment (fun i j p => F i j p - c i j) ρ σ) μ r z := by
  unfold bias
  rw [← face_diff μ ρ r z, ← face_diff μ σ r z]
  unfold jump moment
  ring

private lemma volume_box {r : ℝ} (hr : 0 < r) :
    volume.real (box r) = (2*r)^3 := by
  rw [measureReal_def, Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ r - -r by linarith)]
  ring

lemma flux_bound (F : Tensor) (c : Fin 4 → Fin 4 → ℂ) (ρ σ : Fin 4)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : c ρ σ = c σ ρ)
    (hi : ∀ μ, IntegrableOn (jump (moment F ρ σ) μ r) (box r))
    (h : ∀ p : Space, ∀ κ, |p κ| = r → ∀ μ ν, ‖F μ ν p - c μ ν‖ ≤ 2*s/r^4) :
    ‖fluxOut (moment F ρ σ) 0 r‖ ≤ 256*s := by
  let d := 2*s/r^4
  have hd : 0 ≤ d := by unfold d; positivity
  let E := moment (fun i j p => F i j p - c i j) ρ σ
  have b (μ : Fin 4) (t : ℝ) (ht : |t| = r) (z : Coord) (hz : z ∈ box r) :
      ‖E μ (face μ t z)‖ ≤ 2 * (r*d) := by
    have a (i j : Fin 4) :
        ‖(face μ t z i : ℂ) * (F μ j (face μ t z) - c μ j)‖ ≤ r*d := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (face_bound ht hz i) (h _ μ (by rw [normal, ht]) μ j)
        (norm_nonneg _) hr.le
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (a ρ σ) (a σ ρ))
  have est (μ : Fin 4) : ‖∫ z in box r, jump E μ r z‖ ≤ 64*s := by
    have a (z : Coord) (hz : z ∈ box r) : ‖jump E μ r z‖ ≤ 4*(r*d) := by
      rw [show 4*(r*d) = 2*(r*d) + 2*(r*d) by ring]
      exact (norm_sub_le _ _).trans (add_le_add (b μ r (abs_of_pos hr) z hz)
        (b μ (-r) (by rw [abs_neg, abs_of_pos hr]) z hz))
    refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top a).trans ?_
    rw [volume_box hr]
    unfold d
    field_simp
    exact le_of_eq (by ring)
  have zero : ∑ μ, bias c ρ σ r μ = 0 := by
    simp [bias, Finset.sum_sub_distrib, hc]
  have same : fluxOut (moment F ρ σ) 0 r = ∑ μ, ∫ z in box r, jump E μ r z := by
    rw [flux_eq]
    have eq (μ : Fin 4) : (∫ z in box r, jump E μ r z) =
        (∫ z in box r, jump (moment F ρ σ) μ r z) - volume.real (box r) • bias c ρ σ r μ := by
      unfold E
      simp_rw [← bias_eq F c]
      rw [integral_sub (hi μ) (integrableOn_const measure_Icc_lt_top.ne), setIntegral_const]
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, zero, smul_zero, sub_zero]
  rw [same]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun μ _ => est μ)).trans ?_)
  simp
  linarith

end
end TargetReconstruction.Rotation.Tail
