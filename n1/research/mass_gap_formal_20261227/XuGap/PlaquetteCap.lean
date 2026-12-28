import XuGap.PairBoundary

/-!
# A simultaneous plaquette majorant

Use the original unnormalized autocorrelation. Its maximum occurs
at the identity by translation invariance. At nonnegative coupling
the bound on the product is sharp on each of the two flat fields.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace XuGap

theorem linkCorrelation_le_one_value (u : GaugeSU) :
    linkCorrelation u ≤ linkCorrelation 1 := by
  let L := linkCollar
  let R : GaugeSU → ℝ := fun v => L (u⁻¹ * v)
  have hl : Continuous L := linkCollar_continuous
  have hr : Continuous R := hl.comp (continuous_const.mul continuous_id)
  have hi (f : GaugeSU → ℝ) (h : Continuous f) : Integrable f linkHaar :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh : (∫ v, L v * R v + L v * R v ∂linkHaar) ≤
      ∫ v, L v * L v + R v * R v ∂linkHaar := by
    apply integral_mono (hi _ ((hl.mul hr).add (hl.mul hr))) (hi _ ((hl.mul hl).add (hr.mul hr)))
    intro v
    dsimp
    nlinarith [sq_nonneg (L v - R v)]
  have ht : (∫ v, R v * R v ∂linkHaar) = ∫ v, L v * L v ∂linkHaar :=
    integral_mul_left_eq_self (fun v => L v * L v) u⁻¹
  rw [integral_add (hi _ (hl.mul hr)) (hi _ (hl.mul hr)),
    integral_add (hi _ (hl.mul hl)) (hi _ (hr.mul hr)),ht] at hh
  rw [linkCorrelation, linkCorrelation, inv_one]
  simp only [one_mul]
  exact (show (∫ v, L v * R v ∂linkHaar) ≤ ∫ v, L v * L v ∂linkHaar by linarith)

theorem doubletTrace_bounds (u : GaugeSU) : -2 ≤ doubletTrace u ∧ doubletTrace u ≤ 2 := by
  have h := norm_sub_le (u : ℍ) 1
  rw [gaugeUnitNorm, norm_one] at h
  have e := doubletTrace_defect u
  constructor <;> nlinarith [norm_nonneg ((u : ℍ) - 1)]

theorem faceWeight_cap_value (β : ℝ) (u : GaugeSU) :
    faceWeight β u ≤ faceWeight |β| 1 := by
  obtain ⟨hl, hu⟩ := doubletTrace_bounds u
  simp only [faceWeight, doubletTrace_one]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (linkCorrelation_le_one_value u)
    (linkCorrelation_nonneg u) (Real.exp_pos _).le
  rcases le_total 0 β with h | h
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_nonpos h]
    nlinarith

def flatScale (n : ℕ) (β : ℝ) : ℝ := faceWeight |β| 1 ^ (n^4*6)

theorem flatScale_pos (n : ℕ) (β : ℝ) : 0 < flatScale n β :=
  pow_pos (faceWeight_one_pos _) _

theorem PairBoundary.gauge_cap {n : ℕ} [NeZero n]
    (b : PairBoundary) (β : ℝ) (U : BoxGauge n) :
    b.faceProduct β U ≤ flatScale n β := by
  have he : flatScale n β = ∏ _ : BoxFace n, faceWeight |β| 1 := by
    simp only [flatScale,Finset.prod_const,Finset.card_univ,boxFace_count]
  rw [he]
  cases b <;> simp only [faceProduct,gaugeDensity,magneticDensity] <;>
    exact Finset.prod_le_prod (fun _ _ => faceWeight_nonneg _ _) (fun _ _ => faceWeight_cap_value _ _)

end XuGap

#print axioms XuGap.linkCorrelation_le_one_value
#print axioms XuGap.doubletTrace_bounds
#print axioms XuGap.faceWeight_cap_value
#print axioms XuGap.flatScale_pos
#print axioms XuGap.PairBoundary.gauge_cap
