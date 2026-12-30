import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! The normalized measure `ν` of the unit sphere, and integrability of the coefficients of an expansion. -/

namespace GoT.WardProof.SphereMean

open GoT Theory

variable {T : Theory}

abbrev S3 := Metric.sphere (0 : E4) 1

/-- The normalized measure of the unit sphere. -/
def ν : Measure S3 := ((volume : Measure E4).toSphere Set.univ)⁻¹ • (volume : Measure E4).toSphere

theorem sph_ne : (volume : Measure E4).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  exact mul_ne_zero (by simp) (Metric.measure_ball_pos volume (0 : E4) one_pos).ne'

instance : IsProbabilityMeasure ν :=
  ⟨by rw [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sph_ne (measure_ne_top _ _)]⟩

theorem ave (f : S3 → ℂ) : ⨍ w, f w ∂(volume : Measure E4).toSphere = ∫ w, f w ∂ν := rfl

theorem norm_S3 (w : S3) : ‖(w : E4)‖ = 1 := by simp

theorem shape {w : E4} (hw : ‖w‖ = 1) (S0 : ℝ) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S0) :
    ((s / 2) • w, -((s / 2) • w)) ∈ Theory.Shape (1 / 2) S0 := by
  have nm : ‖(s / 2) • w‖ = s / 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]
  have di : dist ((s / 2) • w) (-((s / 2) • w)) = s := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, nm]; norm_num; ring
  refine ⟨fun e => ?_, ?_, ?_, ?_⟩
  · have e' : (s / 2) • w = -((s / 2) • w) := e
    rw [← e', dist_self] at di; exact s0.ne di
  · change dist ((s / 2) • w) (-((s / 2) • w)) ≤ S0; rw [di]; exact s1
  · change ‖(s / 2) • w‖ ≤ _ * dist ((s / 2) • w) (-((s / 2) • w)); rw [di, nm]; linarith
  · change ‖-((s / 2) • w)‖ ≤ _ * dist ((s / 2) • w) (-((s / 2) • w)); rw [di, norm_neg, nm]; linarith

theorem integrable {n m : ℕ} (S : T.ShortDistance n m) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (ℓ : T.L →ₗ[ℂ] ℂ) :
    Integrable (fun w : S3 => S.cAt V W s w) ν ∧ Integrable (fun w : S3 => ℓ (S.dAt V W s w)) ν := by
  have k := S.continuous (1 / 2) V hV W hW ℓ
  have p : Continuous fun w : S3 => (((s / 2) • (w : E4), -((s / 2) • (w : E4))) : E4 × E4) := by fun_prop
  have m (w : S3) : (((s / 2) • (w : E4), -((s / 2) • (w : E4))) : E4 × E4) ∈ Theory.Shape (1 / 2) (S.r₀ (1 / 2)) :=
    shape (norm_S3 w) _ s0 s1
  exact ⟨(k.1.comp_continuous p m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (k.2.comp_continuous p m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

end GoT.WardProof.SphereMean
