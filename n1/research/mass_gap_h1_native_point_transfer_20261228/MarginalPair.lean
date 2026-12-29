import D4Bridge.MarginalCells

/-! The comparison is made at fixed configuration. Even when the gauge weight vanishes there is no division by a configuration dependent quantity. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {b : Micro S}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {f g : MagCoord → ℝ}

theorem endpoint_bounds (b : Micro S) (hf : 0 ≤ f) (hg : 0 ≤ g) (U : Config b.side) :
    let L := endpointDensity b f (f+g) U
    let R := endpointDensity b g (f+g) U
    let X := endpointDensity b f g U
    X ≤ min L R ∧ min L R ≤ 2 * X ∧ L*R ≤ X*(L+R) := by
  by_cases t : twistedGauge b.β U = 0
  · simp [endpointDensity,t]
  have w := actual_site_sign t
  let F : Site b.side → ℝ := fun i => f (unitSite i)
  let G : Site b.side → ℝ := fun i => g (unitSite i)
  obtain ⟨a,d,p⟩ := marginal_rows (f:=F) (g:=G) w (fun i => hf _) (fun i => hg _)
  let L := profileRow (siteWeight U) F (F+G)
  let R := profileRow (siteWeight U) G (F+G)
  let X := siteForm (siteWeight U) F G
  let m := twistedGauge b.β U
  have pos : 0 ≤ m := gauge_positive _ _
  have h : min (m * L) (m * R) = m * min L R := by
    rcases le_total L R with l|l
    · rw [min_eq_left l, min_eq_left (mul_le_mul_of_nonneg_left l pos)]
    rw [min_eq_right l, min_eq_right (mul_le_mul_of_nonneg_left l pos)]
  have eq : endpointDensity b f g U = m * X :=
    congrArg (m * ·) (profile_row_eq _ F G)
  dsimp only
  rw [eq]
  change m * X ≤ min (m*L) (m*R) ∧ min (m*L) (m*R) ≤ 2*(m*X) ∧
    m*L*(m*R) ≤ m*X*(m*L+m*R)
  rw [h,mul_left_comm 2 m]
  refine ⟨mul_le_mul_of_nonneg_left a pos,mul_le_mul_of_nonneg_left d pos,?_⟩
  calc
    _ = m^2 * (L*R) := by ring
    _ ≤ m^2 * (X*(L+R)) := mul_le_mul_of_nonneg_left p (sq_nonneg _)
    _ = _ := by ring

#print axioms XuGap.NativeSchwartz.endpoint_bounds
end XuGap.NativeSchwartz
