import TargetThinPressure.Window

/-! A single upper bound on the positive-mass scalar on the actual fitted grid. Nonnegativity and the lower bound for the massless vacuum need no additional hypothesis. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
open TargetThinPolynomials TargetThinVolume TargetReconstruction Filter Topology
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m : ℕ} {c : SU2 → ℝ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
theorem pressure_at_radius (hc : IsCutoff c) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    {x : ℕ → ℝ} {C : ℝ} (hx : ∀ᶠ n in atTop, x n ≤ C * (K m n : ℝ))
    {b : ℕ → ℝ} (hb : slow (fun n => (K m n : ℝ)) b)
    (hp : ∀ᶠ n in atTop,
      let w := wilsonFamily (K m n) (β' m n) hc
      let cut := opposite (K m n)
      partition w cut (radius d (K m n) (x n)) ≤ b n * partition w cut 0) :
    witness hc K β' m := by
  have he := radius_live (x := x) hd hk
  refine ⟨_, he, radius_inverse d hk (sublinear_sqrt hk hx), hb.bound ?_⟩
  filter_upwards [he,hp] with n hn ha
  exact ⟨ratio_nonneg _ _ _ hn.1.le hn.2, (div_le_iff₀ (partition_pos _ _)).mpr ha⟩

theorem disk_source (hc : IsCutoff c) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    {x : ℕ → ℝ} {C B : ℝ} (hx : ∀ᶠ n in atTop, x n ≤ C * (K m n : ℝ))
    (hp : ∀ᶠ n in atTop, ratio (K m n) (β' m n) hc (radius d (K m n) (x n)) ≤ B) :
    witness hc K β' m := by
  refine pressure_at_radius hc hd hk hx (slow.const hk B) ?_
  filter_upwards [hp] with n ha
  exact (div_le_iff₀ (partition_pos _ _)).mp ha

end
end TargetThinPressure

#print axioms TargetThinPressure.pressure_at_radius
#print axioms TargetThinPressure.disk_source
