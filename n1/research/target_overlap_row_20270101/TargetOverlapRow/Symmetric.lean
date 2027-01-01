import TargetOverlapRow.Site

/-! The signed reading uses the literal two directions at one site on the doubled gauge law. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
variable (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (r : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def siteCost (m : ℕ) : ℝ := (1 + √3) * (amplitude * rate^m * √3)

theorem nonneg (m : ℕ) : 0 ≤ siteCost m := by
  have h := amp_pos
  have k := rate_pos
  unfold siteCost
  positivity

theorem site_bound (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : 1 + m * 2 < separation y x) :
    Integrable (siteValue x μ a r y ρ σ t β c) (gaugeMeasure (N*2)) ∧
    (∫ U, ‖siteValue x μ a r y ρ σ t β c U‖ ∂gaugeMeasure (N*2)) ≤
      siteCost m * √(1 + 2 * ‖actualCenterSecond N β c‖) ∧
    ‖expectation β c (both x μ a r y ρ σ t)‖ ≤
      siteCost m * √(1 + 2 * ‖actualCenterSecond N β c‖) := by
  have g := cost N β hc
  have f := g.1.const_mul (siteCost m)
  have u := ae_of_all (gaugeMeasure (N*2)) (site_major x μ a r y ρ σ t β hc s m d)
  have v := f.mono' (site_measured x μ a r y ρ σ t β hc) u
  have k := integral_mono_ae v.norm f u
  rw [integral_const_mul] at k
  have z := k.trans (mul_le_mul_of_nonneg_left g.2 (nonneg m))
  have h : (∫ U, siteValue x μ a r y ρ σ t β c U ∂gaugeMeasure (N*2)) =
      expectation β c (both x μ a r y ρ σ t) := by
    unfold siteValue
    rw [integral_div]
    rfl
  rw [← h]
  exact ⟨v, z, (norm_integral_le_integral_norm _).trans z⟩

/-- The sign here includes the minus on the outside of the contact formula,
the two negative first deletions, and the change from the target rotor to −iσ/2. -/
def normalized (β : ℝ) (c : SU2 → ℝ) : ℂ :=
  -((4 / (β : ℂ)) / 2) * (-((-1/2 : ℂ) * expectation β c (both x μ a r y ρ σ t)))

theorem physical_pair {β : ℝ} (hβ : 0 < β) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : 1 + m * 2 < separation y x) :
    ‖normalized x μ a r y ρ σ t β c‖ ≤
      siteCost m * √(1 + 2 * ‖actualCenterSecond N β c‖) / β := by
  have g : normalized x μ a r y ρ σ t β c =
      -expectation β c (both x μ a r y ρ σ t) / β := by
    unfold normalized
    ring
  rw [g, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  exact div_le_div_of_nonneg_right (site_bound x μ a r y ρ σ t β hc s m d).2.2 hβ.le

end
end TargetOverlapRow

#print axioms TargetOverlapRow.siteCost
#print axioms TargetOverlapRow.nonneg
#print axioms TargetOverlapRow.site_bound
#print axioms TargetOverlapRow.normalized
#print axioms TargetOverlapRow.physical_pair
