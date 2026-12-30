import WilsonPatch.JointMass
import BareGauge
import TwistPatch

/-!
# The plaquette loss summed over the six planes and all sites
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)

open Finset
open XuGap.NativePTransitions947 (Mat)
variable {n : ℕ} [NeZero n] {β D : ℝ} {A : Config n}

theorem cover_read (A : Config n) (x : Site n) (i j : Fin 4) :
    fundamental (route (magneticTwist n) (x,i,j) A) = (coverSquare A x i j:Mat) :=
  congrArg (fun u : NativePTransitions947.U => (u:Mat)) (magnetic_route A x i j)

theorem magnetic_density (β : ℝ) (A : Config n) :
    jointGauge (magneticTwist n) β A = twistedGauge β A := by
  unfold jointGauge
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_prod_type (α₁:=Fin 4) (α₂:=Fin 4)]
  simp only [smoothed,uniformPlane,cover_read,twistedGauge,planeWeight]

theorem magnetic_price (c : CollarConstant) (h : 0 ≤ β) {r : ℝ}
    {F : Config n → ℝ} (hf : Integrable F (linkMeasure n)) (a : 0 ≤ r)
    (b : ∀ A, F A ≤ twistedGauge β A * r) :
    (∫ A, F A ∂linkMeasure n) ≤ baseline β n * polarGain β n * r := by
  exact polar_price (magneticTwist n) c h hf a (fun A => by rw [magnetic_density];exact b A)

theorem magnetic_two_sided (c : CollarConstant) (h : 0 ≤ β) (n q : ℕ) [NeZero n] (p : 0 < q)
    (t : c.κ * (32/(q:ℝ))^2 ≤ 1) :
    0 < orbitFloor c β n q ∧
      orbitFloor c β n q ≤ (∫ A, twistedGauge β A ∂linkMeasure n) ∧
      (∫ A, twistedGauge β A ∂linkMeasure n) ≤ baseline β n * polarGain β n := by
  simpa only [magnetic_density] using
    And.intro (orbit_pos c β n q) (And.intro (magnetic_lower c h n q p t)
      (joint_upper (magneticTwist n) c h))

def fineEnough (c : CollarConstant) (D : ℝ) (n : ℕ) :=
  c.κ * (D * (n:ℝ)⁻¹^2)^2 ≤ 1

def controlled (D : ℝ) (A : Config n) := ∀ (x : Site n) (i j : Fin 4), i ≠ j →
  ‖(coverSquare A x i j:Mat)-1‖ ≤ D*(n:ℝ)⁻¹^2

theorem late (c : CollarConstant) (D : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → fineEnough c D n := by
  obtain ⟨N,p⟩ := exists_nat_gt (c.κ * D^2 + 1)
  refine ⟨N,fun n h => ?_⟩
  have a : c.κ * D^2 + 1 < (n:ℝ) := p.trans_le (Nat.cast_le.mpr h)
  have b := mul_nonneg c.pos.le (sq_nonneg D)
  have u : 1 ≤ (n:ℝ) := by linarith
  have v : 0 < (n:ℝ) := by linarith
  have d : (n:ℝ) ≤ (n:ℝ)^4 := le_self_pow₀ u (by decide)
  unfold fineEnough
  rw [show c.κ * (D * (n:ℝ)⁻¹^2)^2 = c.κ * D^2 / (n:ℝ)^4 by
    rw [mul_pow,←pow_mul,inv_pow,←mul_assoc,div_eq_mul_inv]]
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem density_lower (c : CollarConstant) (h : 0 ≤ β) (a : fineEnough c D n)
    (q : controlled D A) : baseFloor c β D n ≤ twistedGauge β A := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let t := rate c β (D*(n:ℝ)⁻¹^2)
  have e : baseFloor c β D n = t^(6*n^4) := by
    unfold baseFloor baseline relative t rate
    rw [mul_pow,←Real.exp_nat_mul]
    congr 2
    push_cast
    field_simp
    ring
  rw [e,←magnetic_density]
  apply joint_lower _ c h a
  rintro ⟨x,i,j⟩ lt
  rw [chord,cover_read,norm_sub_rev]
  exact q x i j lt.ne

theorem positive (c : CollarConstant) (h : 0 ≤ β) (a : fineEnough c D n)
    (q : controlled D A) : twistedGauge β A ≠ 0 :=
  ((floor_pos _ _ _ _).trans_le (density_lower c h a q)).ne'

#print axioms XuGap.MagneticGrid.WilsonPatch.cover_read
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_density
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_price
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_two_sided
#print axioms XuGap.MagneticGrid.WilsonPatch.fineEnough
#print axioms XuGap.MagneticGrid.WilsonPatch.controlled
#print axioms XuGap.MagneticGrid.WilsonPatch.late
#print axioms XuGap.MagneticGrid.WilsonPatch.density_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.positive

end XuGap.MagneticGrid.WilsonPatch
