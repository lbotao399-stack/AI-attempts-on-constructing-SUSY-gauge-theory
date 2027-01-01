import SeaRoster.CenteredReceipt

/-! Scale the estimate on the original sharp roster without making a hypothesis on the all-low part. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
theorem exact_scale (s : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (L K X b : ℝ) :
    factorK s (L*a*X/β) (a*b) * (K*β/a) =
      indexCost s * (L*X/(β*b))^s * (L*K*X) := by
  have e : L*a*X/β/(a*b) = L*X/(β*b) := by
    rw [div_div, mul_left_comm β, mul_comm L a, mul_assoc a, mul_div_mul_left _ _ ha.ne']
  rw [factorK,e,mul_assoc,show L*a*X/β * (K*β/a) = L*K*X by field_simp; ring]

theorem six_cost {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (L K X b : ℝ) :
    factorK 1 (L*a*X/β) (a*b) * (K*β/a) = 45 * L^2 * K * X^2 / (β*b) := by
  rw [exact_scale 1 ha hβ,values.2.1,pow_one]
  ring

theorem every_fixed_order {α : Type*} {l : Filter α} {D P b : α → ℝ}
    (u : ∀ᶠ x in l, 0 ≤ D x / b x ∧ D x / b x ≤ 1)
    (v : Tendsto (fun x => D x / b x * (D x * P x)) l (𝓝 0)) (s : ℕ) :
    Tendsto (fun x => factorK (s+1) (D x) (b x) * P x) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun x => indexCost (s+1) * ‖D x / b x * (D x * P x)‖) l (𝓝 0) from
      by simpa using (tendsto_const_nhds (x:=indexCost (s+1))).mul v.norm)
  filter_upwards [u] with x hx
  rw [show factorK (s+1) (D x) (b x) * P x =
    (D x/b x)^s * (indexCost (s+1) * (D x/b x * (D x*P x))) by rw [factorK,pow_succ]; ring,
    norm_mul,norm_mul (indexCost _),Real.norm_of_nonneg (indexCost_nn _),
    Real.norm_of_nonneg (pow_nonneg hx.1 s)]
  exact mul_le_of_le_one_left (mul_nonneg (indexCost_nn _) (norm_nonneg _))
    (pow_le_one₀ hx.1 hx.2)

#print axioms XuGap.SeaRoster.exact_scale
#print axioms XuGap.SeaRoster.six_cost
#print axioms XuGap.SeaRoster.every_fixed_order

end XuGap.SeaRoster
