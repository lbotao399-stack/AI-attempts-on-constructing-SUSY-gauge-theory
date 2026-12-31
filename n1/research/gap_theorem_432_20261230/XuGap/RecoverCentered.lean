import XuGap.ShiftLimit

/-!
# Removal of the zero transfer for a centered local field

Geometric annular bounds imply norm convergence, uniformly in
the translation. The limit has constant matrix elements, which
the vacuum argument forces to vanish.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {E : EnergyPieces D H}

variable [CompleteSpace H] {T : VacuumTranslations H} {F : PointForm E}
    {A : Momentum → H →L[ℂ] H}

theorem shellRead_element (a : RegularBand A) (g : 𝓢(Momentum, ℂ))
    (τ : ℝ) (x : Momentum) (u v : H) :
    ⟪u,shellRead g τ (fun y => A (x+y)) v⟫_ℂ =
      spaceSmear (inverseKernel g) (fun y => ⟪u,A y v⟫_ℂ) τ x := by
  let L := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  have h := L.integral_comp_comm ((a.shift x).integrable (inverseKernel g) τ)
  simp only [map_smul,smul_eq_mul] at h
  exact h.symm

structure CenteredBand (T : VacuumTranslations H) (F : PointForm E)
    (A : Momentum → H →L[ℂ] H) where
  field : CenteredLocal T F
  regular : RegularBand A
  left : H → D
  right : H → D
  realize : ∀ x u v, ⟪u,A x v⟫_ℂ = F.read x (left u) (right v)

variable (a : CenteredBand T F A)

include a

theorem CenteredBand.element (g : 𝓢(Momentum, ℂ)) {τ : ℝ} (ht : 0 < τ) (u v : H) :
    ExcludesConstant (fun x => ⟪u,shellRead g τ (fun y => A (x+y)) v⟫_ℂ) := by
  simp_rw [shellRead_element a.regular,a.realize]
  exact a.field.constant ht _ _ _

theorem CenteredBand.no_constant (g : 𝓢(Momentum, ℂ)) {τ : ℕ → ℝ} (hp : ∀ j, 0 < τ j)
    {Z : H →L[ℂ] H} {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ j x, ‖shellRead g (τ j) (fun y => A (x+y)) - Z‖ ≤ δ j) : Z = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  let z := ⟪u,Z v⟫_ℂ
  have hc : ExcludesConstant (fun _ => z) := by
    refine ExcludesConstant.limit (fun j => a.element g (hp j) u v)
      (δ := fun j => ‖u‖ * (δ j * ‖v‖))
      (by simpa using (hd.mul_const ‖v‖).const_mul ‖u‖) ?_
    intro j x
    unfold z
    rw [← inner_sub_right,← sub_apply]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_of_opNorm_le _ (h j x) v) (norm_nonneg _))
  have hz := hc z 0 (fun _ => by simp)
  rw [zero_apply,inner_zero_right]
  exact norm_le_zero_iff.mp hz

theorem CenteredBand.recover (g : 𝓢(Momentum, ℂ)) {τ : ℕ → ℝ}
    (hp : ∀ j, 0 < τ j) (ht : Tendsto τ atTop (𝓝 0))
    {C q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ j x, ‖shellRead g (τ j) (fun y => A (x+y)) -
      shellRead g (τ (j+1)) (fun y => A (x+y))‖ ≤ C*q^j) :
    Tendsto (fun j => shellRead g (τ j) A) atTop (𝓝 0) ∧
      ∀ j, ‖shellRead g (τ j) A‖ ≤ C*q^j / (1-q) := by
  let U (x : Momentum) (j : ℕ) := shellRead g (τ j) (fun y => A (x+y))
  have hh (x : Momentum) (j : ℕ) : dist (U x j) (U x (j+1)) ≤ C*q^j := by
    rw [dist_eq_norm]
    exact h j x
  have h0 : U 0 = fun j => shellRead g (τ j) A := by simp [U]
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq' (hh 0))
  rw [h0] at hz
  have he (x : Momentum) : Tendsto (U x) atTop (𝓝 Z) := by
    simpa [U] using (a.regular.shell_shift g x hp ht).add hz
  have hu (j : ℕ) (x : Momentum) : ‖U x j - Z‖ ≤ C*q^j / (1-q) := by
    rw [← dist_eq_norm]
    exact dist_le_of_le_geometric_of_tendsto _ _ hq' (hh x) (he x) j
  have hd : Tendsto (fun j : ℕ => C*q^j/(1-q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C).div_const (1-q)
  have e : Z = 0 := a.no_constant g hp hd hu
  subst Z
  exact ⟨hz,fun j => by simpa only [h0,sub_zero] using hu j 0⟩

end XuGap
