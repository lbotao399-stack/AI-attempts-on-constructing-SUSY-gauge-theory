import TargetReconstruction.ScalingClause.HalfPlane
import TargetReconstruction.ScalingClause.Energy

/-! # The continuation, smeared in space-time, at imaginary times

`Pair.smeared`: at the times `-iσ₀`, `-iσ₁` with `σ₁ < σ₀` it is the two-point function against the profile for the time `σ₀ - σ₁`. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap
open Wick (lower)
noncomputable section

/-- The points `x` with `z` added to the times. -/
def point (x : Fin 2 → Space) (z : Fin 2 → ℂ) : Fin 2 → Fin 4 → ℂ := fun j μ => x j μ + if μ = 3 then z j else 0

/-- The continuation at the times `z`, smeared with `κ₀` and `κ₁`. -/
def smear (C : (Fin 2 → Fin 4 → ℂ) → ℂ) (κ₀ κ₁ : Test) (z : Fin 2 → ℂ) : ℂ := ∫ x : Fin 2 → Space, κ₀ (x 0) * κ₁ (x 1) * C (point x z)

theorem point_mem (x : Fin 2 → Space) {z : Fin 2 → ℂ} (h : (z 0).im < (z 1).im) : point x z ∈ tube 2 := by
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
  simp only [point, lorentzForm, metric, Fin.sum_univ_four]
  simp only [↓reduceIte, sub_im, add_im, ofReal_im, zero_add, Fin.reduceEq, sub_self, mul_zero, add_zero, one_mul]
  constructor
  · linarith
  · nlinarith

theorem shifted_eq (ε : ℝ) (x : Fin 2 → Space) : shifted ε x = point x ![-(2 * ε * I), -(ε * I)] := by
  funext j μ
  by_cases h : μ = 3
  · fin_cases j <;> simp [shifted, point, h] <;> ring
  · simp [shifted, point, h]

theorem smear_shift (C : (Fin 2 → Fin 4 → ℂ) → ℂ) (κ₀ κ₁ : Test) (z : Fin 2 → ℂ) (a b : ℝ) :
    smear C κ₀ κ₁ ![z 0 + a, z 1 + b] = smear C (tr (a • e) κ₀) (tr (b • e) κ₁) z := by
  rw [smear, ← integral_sub_right_eq_self _ (![a • e, b • e] : Fin 2 → Space)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, tr_apply]
  congr 2
  funext j μ
  by_cases h : μ = 3
  · subst h; fin_cases j <;> simp [point]
  · fin_cases j <;> simp [point, h, e_of_ne h]

theorem compact_tr {g : Test} (hg : HasCompactSupport g) (a : Space) : HasCompactSupport (tr a g) :=
  hg.comp_homeomorph (Homeomorph.subRight a)

variable {W : Test → Test → ℂ} {C : (Fin 2 → Fin 4 → ℂ) → ℂ} {p : 𝓢(ℝ, ℂ)}

theorem smear_differentiable (hC : DifferentiableOn ℂ C (tube 2)) {κ₀ κ₁ : Test} (h₀ : HasCompactSupport κ₀) (h₁ : HasCompactSupport κ₁)
    (α β : Fin 2 → ℂ) {U : Set ℂ} (hU : IsOpen U) (h : ∀ w ∈ U, (α 0 + w * β 0).im < (α 1 + w * β 1).im) :
    DifferentiableOn ℂ (fun w => smear C κ₀ κ₁ fun j => α j + w * β j) U := by
  let K : Set (Fin 2 → Space) := Set.univ.pi ![tsupport κ₀, tsupport κ₁]
  have hK : IsCompact K := isCompact_univ_pi fun j => by fin_cases j <;> [exact h₀.isCompact; exact h₁.isCompact]
  have e (w : ℂ) : smear C κ₀ κ₁ (fun j => α j + w * β j) = ∫ x in K, κ₀ (x 0) * κ₁ (x 1) * C (point x fun j => α j + w * β j) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have : x 0 ∉ tsupport κ₀ ∨ x 1 ∉ tsupport κ₁ := by
      by_contra! hh; refine hx fun j _ => ?_; fin_cases j <;> [exact hh.1; exact hh.2]
    rcases this with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]
  rw [funext e]
  refine Wick.differentiableOn_setIntegral hK hU ?_ fun x _ => ?_
  · refine ContinuousOn.mul (by have := κ₀.continuous; have := κ₁.continuous; fun_prop) (hC.continuousOn.comp ?_ fun q hq => point_mem _ (h _ hq.1))
    refine Continuous.continuousOn (continuous_pi fun j => continuous_pi fun μ => ?_)
    simp only [point]
    split_ifs <;> fun_prop
  · refine DifferentiableOn.const_mul (hC.comp (fun w _ => DifferentiableAt.differentiableWithinAt ?_) fun w hw => point_mem _ (h _ hw)) _
    refine differentiableAt_pi.mpr fun j => differentiableAt_pi.mpr fun μ => ?_
    simp only [point]
    split_ifs <;> fun_prop

theorem Pair.diag (D : Pair W C) (P : Profile p) {κ₀ κ₁ : Test} (h₀ : HasCompactSupport κ₀) (h₁ : HasCompactSupport κ₁) {σ : ℝ} (hσ : 0 < σ) :
    smear C κ₀ κ₁ ![-(2 * σ * I), -(σ * I)] = ∫ t, scaled p 0 σ t * W κ₀ (tr (t • e) κ₁) := by
  obtain ⟨M, hM⟩ := D.bounded κ₀ κ₁
  obtain ⟨R, dR, bR, hR⟩ := halfPlane P (fun t => W κ₀ (tr (t • e) κ₁)) ((D.continuous κ₀ κ₁).comp (by fun_prop)) (fun t => hM _)
    fun q cq iq hq => D.line κ₀ κ₁ q cq iq hq
  have ev (w : ℂ) : (fun j => (0 : Fin 2 → ℂ) j + w * (![2, 1] : Fin 2 → ℂ) j) = ![2 * w, w] := by
    funext j; fin_cases j <;> simp [mul_comm]
  have dN : DifferentiableOn ℂ (fun w => smear C κ₀ κ₁ ![2 * w, w]) lower := by
    have := smear_differentiable D.analytic h₀ h₁ 0 ![2, 1] Wick.isOpen_lower fun w (hw : w.im < 0) => by simp; linarith
    simpa only [ev] using this
  have z := Wick.lower_zero (dN.sub dR) (fun t => ?_) (-(σ * I)) (by simp [lower, hσ])
  · have h := hR 0 σ hσ
    rw [ofReal_zero, zero_sub] at h
    simp only [Pi.sub_apply, sub_eq_zero] at z
    rw [← h, ← z]; congr 2; ring
  · have h1 := (D.boundary (tr ((2 * t) • e) κ₀) (tr (t • e) κ₁)).sub (bR t)
    have h2 : W (tr ((2 * t) • e) κ₀) (tr (t • e) κ₁) = W κ₀ (tr (-t • e) κ₁) := by
      rw [← D.shift ((2 * t) • e) κ₀, tr_tr, ← add_smul, show 2 * t + -t = t by ring]
    rw [h2, sub_self] at h1
    refine h1.congr fun ε => ?_
    simp only [Pi.sub_apply, shifted_eq]
    congr 1
    refine (smear_shift C κ₀ κ₁ ![-(2 * ε * I), -(ε * I)] (2 * t) t).symm.trans ?_
    congr 1
    funext j; fin_cases j <;> simp <;> ring

/-- The smeared continuation at two imaginary times. -/
theorem Pair.smeared (D : Pair W C) (P : Profile p) {κ₀ κ₁ : Test} (h₀ : HasCompactSupport κ₀) (h₁ : HasCompactSupport κ₁) {σ₀ σ₁ : ℝ} (h : σ₁ < σ₀) :
    smear C κ₀ κ₁ ![-(σ₀ * I), -(σ₁ * I)] = ∫ t, scaled p 0 (σ₀ - σ₁) t * W κ₀ (tr (t • e) κ₁) := by
  have hσ : 0 < σ₀ - σ₁ := sub_pos.mpr h
  set σ := σ₀ - σ₁ with eσ
  set c := ∫ t, scaled p 0 σ t * W κ₀ (tr (t • e) κ₁) with hc
  let G : ℂ → ℂ := fun ζ => smear C κ₀ κ₁ fun j => (![-(2 * σ * I), -(σ * I)] : Fin 2 → ℂ) j + ζ * (1 : Fin 2 → ℂ) j
  have dG : DifferentiableOn ℂ G Set.univ := smear_differentiable D.analytic h₀ h₁ _ _ isOpen_univ fun w _ => by simp; linarith
  have real (t : ℝ) : G t = c := by
    have h1 := smear_shift C κ₀ κ₁ ![-(2 * σ * I), -(σ * I)] t t
    have h2 := D.diag P (compact_tr h₀ (t • e)) (compact_tr h₁ (t • e)) hσ
    have h3 : (fun j => (![-(2 * σ * I), -(σ * I)] : Fin 2 → ℂ) j + (t : ℂ) * (1 : Fin 2 → ℂ) j) = ![(![-(2 * σ * I), -(σ * I)] : Fin 2 → ℂ) 0 + t, (![-(2 * σ * I), -(σ * I)] : Fin 2 → ℂ) 1 + t] := by
      funext j; fin_cases j <;> simp
    simp only [G, h3]
    rw [h1, h2, hc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    rw [tr_tr, add_comm, ← tr_tr, D.shift]
  have eq : G = fun _ => c := by
    refine AnalyticOnNhd.eq_of_frequently_eq (𝕜 := ℂ) (z₀ := 0) (dG.analyticOnNhd isOpen_univ) analyticOnNhd_const ?_
    have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · exact (continuous_ofReal.tendsto' 0 0 (by simp)).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_zero]; positivity
    exact t.frequently (Frequently.of_forall fun n => real _)
  have := congrFun eq ((σ₀ - 2 * σ₁ : ℝ) * I)
  simp only [G] at this
  rw [← this]; congr 1
  funext j; fin_cases j <;> simp [eσ] <;> ring

end
end TargetReconstruction.Scaling
