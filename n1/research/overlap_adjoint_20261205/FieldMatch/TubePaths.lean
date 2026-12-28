import TubePull

/-! # Smooth special linear paths for every traceless infinitesimal matrix -/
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

def spinArc (a b c : ℂ) (t : ℝ) : SL2 :=
  ⟨!![Complex.exp (t*a), (t:ℂ)*b; (t:ℂ)*c, (1 + (t:ℂ)*b*((t:ℂ)*c))*Complex.exp (-(t*a))],
    by
      rw [det_fin_two]
      change Complex.exp (t*a) * ((1+(t:ℂ)*b*((t:ℂ)*c))*Complex.exp (-(t*a))) -
        (t:ℂ)*b*((t:ℂ)*c) = 1
      rw [mul_left_comm,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one,add_sub_cancel_right]⟩

theorem spin_arc_start (a b c : ℂ) : spinArc a b c 0 = 1 := by
  apply Subtype.ext
  change (spinArc a b c 0 : Mat2) = (↑(1 : SL2) : Mat2)
  rw [SpecialLinearGroup.coe_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spinArc,Matrix.one_apply]

theorem spin_arc_smooth (a b c : ℂ) : ContDiff ℝ 1 (fun t => spinGrid (spinArc a b c t)) := by
  have m (u : ℂ) : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)*u) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have k : ContDiff ℝ 1 (fun t : ℝ =>
      (1 + (t:ℂ)*b*((t:ℂ)*c))*Complex.exp (-(t*a))) :=
    (contDiff_const.add ((m b).mul (m c))).mul (m a).neg.cexp
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [spinGrid,spinArc]
  · exact (m a).cexp
  · exact m b
  · exact m c
  · exact k

theorem spin_arc_cont (a b c : ℂ) : Continuous (spinArc a b c) := by
  change @Continuous ℝ SL2 _ (TopologicalSpace.induced spinGrid inferInstance) (spinArc a b c)
  exact continuous_induced_rng.mpr (spin_arc_smooth a b c).continuous

theorem spin_arc_inverse (a b c : ℂ) : ContDiff ℝ 1 (spinPath (spinArc a b c)) := by
  have m (u : ℂ) : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)*u) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have k : ContDiff ℝ 1 (fun t : ℝ =>
      (1 + (t:ℂ)*b*((t:ℂ)*c))*Complex.exp (-(t*a))) :=
    (contDiff_const.add ((m b).mul (m c))).mul (m a).neg.cexp
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ 1 (fun t => (↑((spinArc a b c t)⁻¹) : Mat2) i j)
  simp only [SpecialLinearGroup.coe_inv,adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [spinArc]
  · exact k
  · exact (m b).neg
  · exact (m c).neg
  · exact (m a).cexp

def spinSlope (a b c : ℂ) : SpinGrid := !![a,b;c,-a]

theorem spin_arc_deriv (a b c : ℂ) :
    HasDerivAt (fun t => spinGrid (spinArc a b c t)) (spinSlope a b c) 0 := by
  have ha := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a
  have hb := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const b
  have hc := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa using ha.cexp
  · simpa using hb
  · simpa using hc
  · simpa using (((hb.mul hc).const_add 1).mul ha.neg.cexp)

#print axioms XuGap.EnergyUnits.spin_arc_start
#print axioms XuGap.EnergyUnits.spin_arc_smooth
#print axioms XuGap.EnergyUnits.spin_arc_cont
#print axioms XuGap.EnergyUnits.spin_arc_inverse
#print axioms XuGap.EnergyUnits.spin_arc_deriv

end EnergyUnits
end XuGap
