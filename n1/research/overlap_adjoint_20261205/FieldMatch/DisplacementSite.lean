import DisplacementAlgebra
import XuGap.PointMotion
import XuGap.ChartDirection

/-!
# Displacing the actual fields at one insertion

The determinant-one spin frame, scalar descent and exceptional curl
supply the three local operators on every common nonnegative cut.
The displacement is an arbitrary real four-vector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

omit [CompleteSpace H] in
theorem ray_generator (J : JointSpectrum H) (u : WeylPair) :
    BandGenerator J (fun e => J.rayMoment e u) where
  right := by
    intro d e hd h
    change spinEval u (fun i => polar_moment J i (conj u) e) * J.cut d =
      spinEval u (fun i => polar_moment J i (conj u) d)
    simp only [spinEval,add_mul,smul_mul_assoc,(moment_generator J _ _).right hd h]
  borel := by
    intro e he f hf
    have m (i : Fin 2) := ((moment_generator J i (conj u)).borel he hf).eq
    change spinEval u (fun i => polar_moment J i (conj u) e) * _ =
      _ * spinEval u (fun i => polar_moment J i (conj u) e)
    simp only [spinEval,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,m]

theorem motion_action (he : 0 ≤ e) (w : Momentum) (v : V) :
    C.full (F.motionD w v) e = bandTranslate (J.vectorMoment w e) (C.full v e) := by
  rw [F.motion_read]
  exact C.vector_action he w v

variable {u z : WeylPair} {B : V}
  (h : PointScalar F φ) (det : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
  (a : SpecialCurl F (conj u) z B)

include h det in
theorem ray_site (he : 0 ≤ e) :
    bandAct (Z₀.spinBandBar e (conj z)) true (C.full (F.rayCurrent u) e) =
      bandTranslate (J.rayMoment e u) (C.full φ e) := by
  rw [← C.polar_bar (F.current_odd u) _ he,h.ray_first det]
  exact C.ray_action he φ u

include h det in
theorem tangent_site (he : 0 ≤ e) (w : Momentum) :
    bandAct (Z₀.spinBandBar e (conj z)) true (C.full (F.oneForm w (conj u)) e) =
      bandTranslate (J.vectorMoment w e) (C.full φ e) := by
  rw [← C.polar_bar (F.oneForm_odd w (conj u)) _ he,h.along det,motion_action C he]

include h det a in
theorem curl_site (he : 0 ≤ e) (w : Momentum) :
    bandTranslate (J.vectorMoment w e) (C.full (F.rayCurrent u) e) -
      bandTranslate (J.rayMoment e u) (C.full (F.oneForm w (conj u)) e) =
        bandAct (Z₀.spinBandBar e (conj z)) false (C.full (F.movingPrimitive w u z B) e) := by
  rw [← motion_action C he,h.ray_curl det a,map_add,Pi.add_apply,
    C.polar_bar (a.primitive_even w) _ he,C.ray_action he]
  exact add_sub_cancel_left _ _

#print axioms XuGap.EnergyUnits.ray_generator
#print axioms XuGap.EnergyUnits.motion_action
#print axioms XuGap.EnergyUnits.ray_site
#print axioms XuGap.EnergyUnits.tangent_site
#print axioms XuGap.EnergyUnits.curl_site
end EnergyUnits
end XuGap
