import ChargeLimit.PairLine
import ChargeLimit.LineUniqueness

/-! Restriction of the joint spectral axiom to a future line. -/
noncomputable section
open MeasureTheory Paper Complex Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Spectrum

def Future (v : X) : Prop :=
  ∀ p : Fin 4 → ℝ, 0 ≤ p 3 → 0 ≤ lorentzForm p p → 0 ≤ lorentzForm p v

def phase (p : Fin 4 → ℝ) (x : X) : ℂ := exp (I * lorentzForm p x)

lemma phase_cont (p : Fin 4 → ℝ) : Continuous (phase p) := by
  unfold phase lorentzForm
  fun_prop

lemma phase_norm (p : Fin 4 → ℝ) (x : X) : ‖phase p x‖ ≤ 1 :=
  (norm_exp_I_mul_ofReal _).le

lemma phase_add (p : Fin 4 → ℝ) (a v : X) (t : ℝ) :
    phase p (a + t • v) = exp (I * (lorentzForm p v : ℂ) * t) * phase p a := by
  have he : lorentzForm p (a + t • v : X) =
      lorentzForm p v * t + lorentzForm p a := by
    unfold lorentzForm
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [phase,he,ofReal_add,ofReal_mul,mul_add,← mul_assoc,exp_add]
  rfl

lemma plane_zero {v : X} (hv : Future v) {g : ℝ → ℂ} (hg : Envelope g)
    (ho : orthogonal g) (k : Test) (p : Fin 4 → ℝ) (hp : 0 ≤ p 3)
    (hq : 0 ≤ lorentzForm p p) :
    (∫ a : X, exp (I * lorentzForm p a) * lineTest v k hg a) = 0 := by
  simp_rw [mul_comm (exp _)]
  change (∫ a : X, lineTest v k hg a * phase p a) = 0
  rw [pair_line v k hg (phase_cont p) (phase_norm p)]
  have hl (a : X) : line v (phase p) g a = 0 := by
    unfold line
    simp_rw [phase_add,← mul_assoc]
    rw [integral_mul_const,ho _ (hv p hp hq),zero_mul]
  simp [hl]

variable {T : QuantumTheory} (W : IsWightman T) (u w : T.H)

def coefficient (x : X) : ℂ := ⟪u,T.poincare x 1 w⟫_ℂ

include W in
lemma orbit_cont : Continuous fun x : X => T.poincare x 1 w :=
  (W.poincare_continuous w).comp (continuous_id.prodMk continuous_const)

include W in
lemma coefficient_cont : Continuous (coefficient (T:=T) u w) :=
  continuous_const.inner (orbit_cont W w)

lemma coefficient_bound (x : X) : ‖coefficient (T:=T) u w x‖ ≤ ‖u‖ * ‖w‖ := by
  unfold coefficient
  exact (norm_inner_le_norm _ _).trans (by rw [LinearIsometryEquiv.norm_map])

include W in
lemma pair_zero {v : X} (hv : Future v) {g : ℝ → ℂ} (hg : Envelope g)
    (ho : orthogonal g) (k : Test) :
    (∫ a, lineTest v k hg a * coefficient (T:=T) u w a) = 0 := by
  let f := lineTest v k hg
  have hi : Integrable (fun a : X => f a • T.poincare a 1 w) := by
    refine (f.integrable.norm.mul_const ‖w‖).mono'
      (f.continuous.smul (orbit_cont W w)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun a => by simp only [norm_smul,LinearIsometryEquiv.norm_map,le_refl]
  have h := ((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm hi
  rw [W.spectrum _ (plane_zero hv hg ho k) w,map_zero] at h
  change (∫ a : X, ⟪u,f a • T.poincare a 1 w⟫_ℂ) = 0 at h
  simp_rw [inner_smul_right] at h
  exact h

include W in
theorem line_positive {v : X} (hv : Future v) (a : X) :
    Positive (fun t => coefficient (T:=T) u w (a + t • v)) :=
  fun _ hg ho => separate v hg (coefficient_cont W u w) (coefficient_bound u w)
    (pair_zero W u w hv hg ho) a

include W in
theorem line_zero {v : X} (hv : Future v) (a : X) {x : ℝ}
    (hx : ∀ᶠ t in 𝓝 x, coefficient (T:=T) u w (a + t • v) = 0) :
    coefficient (T:=T) u w a = 0 := by
  have h := zero_at_origin ((coefficient_cont W u w).comp
    (show Continuous (fun t : ℝ => a + t • v) by fun_prop))
    (fun _ => coefficient_bound u w _) (line_positive W u w hv a) hx
  simpa using h

end ChargeLimit.Spectrum
