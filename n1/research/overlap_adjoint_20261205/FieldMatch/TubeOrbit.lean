import TubeLinear

/-! # Unitary transitivity for the exact contragredient column -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



open Matrix
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable [MeasurableSpace G] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {g : G}

def tubeColumn (h : SL2) (u : WeylPair) : WeylPair :=
  (↑(h⁻¹) : Mat2)ᵀ.mulVecLin u

theorem tube_column_mul (h k : SL2) (u : WeylPair) :
    tubeColumn (h*k) u = tubeColumn h (tubeColumn k u) := by
  simp only [tubeColumn,_root_.mul_inv_rev,SpecialLinearGroup.coe_mul,Matrix.transpose_mul,
    Matrix.mulVecLin_mul,LinearMap.comp_apply]

theorem tube_column_one (u : WeylPair) : tubeColumn 1 u = u := by
  simp [tubeColumn,SpecialLinearGroup.coe_one]

theorem tube_first_column {u : WeylPair}
    (a : Complex.normSq (u 0) + Complex.normSq (u 1) = 1) :
    ∃ r : SU2, tubeColumn r.val (spinUnit 0) = u := by
  obtain ⟨r,h,k⟩ := rotation_column_exists (conj (u 0)) (conj (u 1)) (by simpa using a)
  refine ⟨r,?_⟩
  rw [tubeColumn,← rotation_star,Matrix.mulVecLin_apply,spinUnit,mulVec_single_one]
  funext i
  fin_cases i <;> simp [Matrix.conjTranspose_apply,Complex.star_def,h,k]

theorem tube_transitive {z : UniformGradient.Z} (hz : UniformGradient.det z (perp z) = 1)
    {u : WeylPair} (a : Complex.normSq (u 0) + Complex.normSq (u 1) = 1) :
    ∃ r : SU2, tubeColumn r.val (components (bar z)) = u := by
  obtain ⟨r,hr⟩ := tube_first_column (u := components (bar z)) (rotation_column (spinTurn z hz) 0)
  obtain ⟨s,hs⟩ := tube_first_column a
  refine ⟨s*r⁻¹,?_⟩
  change tubeColumn (s.val*r.val⁻¹) (components (bar z)) = u
  rw [← hr,← tube_column_mul,inv_mul_cancel_right,hs]

theorem tube_normalize {u : WeylPair} (hu : u ≠ 0) :
    ∃ (r : ℝ) (w : WeylPair), Complex.normSq (w 0) + Complex.normSq (w 1) = 1 ∧
      tubeWeights u = (r:ℂ)^3 • tubeWeights w := by
  let a := Complex.normSq (u 0) + Complex.normSq (u 1)
  have ha : 0 < a := by
    have h : 0 ≤ a := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    refine h.lt_of_ne fun h' => hu ?_
    have g := add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg (u 0))
      (Complex.normSq_nonneg (u 1)) |>.mp h'.symm
    funext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp g.1
    exact Complex.normSq_eq_zero.mp g.2
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  let w := ((r⁻¹:ℝ) : ℂ) • u
  have h : u = (r:ℂ) • w := by
    simp [w,smul_smul,hr.ne']
  refine ⟨r,w,?_,?_⟩
  · simp only [w,Pi.smul_apply,smul_eq_mul,map_mul,Complex.normSq_ofReal,← mul_add]
    rw [← sq,inv_pow]
    change (Real.sqrt a ^ 2)⁻¹ * a = 1
    rw [Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  rw [h]
  funext i j k
  change ((r:ℂ) * w i) * (conj ((r:ℂ) * w j) * conj ((r:ℂ) * w k)) =
    (r:ℂ)^3 * (w i * (conj (w j) * conj (w k)))
  rw [map_mul,map_mul,Complex.conj_ofReal]
  ring

#print axioms XuGap.EnergyUnits.tube_column_mul
#print axioms XuGap.EnergyUnits.tube_column_one
#print axioms XuGap.EnergyUnits.tube_first_column
#print axioms XuGap.EnergyUnits.tube_transitive
#print axioms XuGap.EnergyUnits.tube_normalize

end EnergyUnits
end XuGap
