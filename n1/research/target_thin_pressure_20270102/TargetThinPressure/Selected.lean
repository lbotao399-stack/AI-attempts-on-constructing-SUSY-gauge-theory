import TargetThinPressure.Plateau

/-! The original schedule gives this implication on one common array. Only a scalar estimate at one mass is used at each cutoff. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
open TargetThinPolynomials TargetThinVolume TargetReconstruction Filter Topology
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m : ℕ} {c : SU2 → ℝ} {β' : ℕ → ℕ → ℝ}
  {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
theorem selected (hc : IsCutoff c) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    {L : ℕ → ℝ} (hL : ∀ i, 2 ≤ L i) {z₀ : ℝ} (hz : 1 ≤ z₀)
    {j : ℕ → ℕ} {x₀ κ B : ℝ}
    (he : ∀ᶠ n in atTop, (K m n : ℝ) = z₀ * ∏ i ∈ Finset.range (j n), L i)
    (hp : ∀ᶠ n in atTop, ratio (K m n) (β' m n) hc
      (radius d (K m n) (x₀ + κ * ∑ i ∈ Finset.range (j n), Real.log (L i))) ≤ B) :
    witness hc K β' m := by
  refine disk_source hc hd hk (C := |x₀| + |κ|) ?_ hp
  filter_upwards [he] with n h
  rw [h]
  exact grid_growth hL hz _

theorem constant_ratio (hc : IsCutoff c) {d : ℝ} (hd : 0 < d)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    {L z₀ : ℝ} (hL : 2 ≤ L) (hz : 1 ≤ z₀)
    {j : ℕ → ℕ} {x₀ κ B : ℝ}
    (he : ∀ᶠ n in atTop, (K m n : ℝ) = z₀ * L^(j n))
    (hp : ∀ᶠ n in atTop, ratio (K m n) (β' m n) hc
      (radius d (K m n) (x₀ + (j n:ℝ) * (κ * Real.log L))) ≤ B) :
    ∀ q, centerAt c K β' m q := by
  apply centered_of_witness (hc := hc) hk
  refine disk_source hc hd hk (C := |x₀| + |κ|) ?_ hp
  filter_upwards [he] with n h
  rw [h]
  exact affine_growth hL hz _

end
end TargetThinPressure

#print axioms TargetThinPressure.selected
#print axioms TargetThinPressure.constant_ratio
