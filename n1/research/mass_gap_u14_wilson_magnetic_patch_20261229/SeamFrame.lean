import WilsonPatch.LoopFrame
import CoverSeam

/-!
# The magnetic crossover is central before and after an arbitrary change of frame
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


open XuGap.ActualFiniteSU2OverlapU01 (advance plaquette)
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (gamma_SU)
variable {n : ℕ} [NeZero n]

def transitions (n : ℕ) : Config n := fun p =>
  special (gamma (wind p.1 p.2)) (gamma_SU _)

def magneticTwist (n : ℕ) : Twist n :=
  fun f => (transitions n (f.1,f.2.1),transitions n (f.1,f.2.2))

theorem unitary_inv (u : SU2) : unitaryLink u⁻¹ = (unitaryLink u)⁻¹ := by
  apply mul_left_cancel (a:=unitaryLink u)
  rw [←unitary_product,mul_inv_cancel,mul_inv_cancel]
  exact Units.ext rfl

theorem link_injective : Function.Injective unitaryLink := by
  intro u v h
  exact Subtype.ext (Subtype.ext (congrArg (fun a : U => (a:Mat)) h))

theorem magnetic_route (A : Config n) (x : Site n) (i j : Fin 4) :
    unitaryLink (route (magneticTwist n) (x,i,j) A) = coverSquare A x i j := by
  simp only [route,magneticTwist,transitions,east,north,west,south,
    unitary_product,unitary_inv,special_unit]
  rfl

theorem route_crossing (A : Config n) (x : Site n) (i j : Fin 4) (p : i ≠ j) :
    unitaryLink (route (fun _ => (1,1)) (x,i,j) (seam A)) =
      crossing (wind x i) (wind x j) * unitaryLink (route (magneticTwist n) (x,i,j) A) := by
  rw [magnetic_route]
  apply Units.ext
  rw [←plaquette_conversion A x i j p]
  change fundamental _ = _
  simp only [route,east,north,west,south,one_mul,mul_one,inv_one,plaquette,fund_mul,fund_inv]

theorem seam_change (A : Config n) (g : Sites n) :
    seam (changeFrame (transitions n) g A) = changeFrame 1 g (seam A) := by
  funext p
  simp only [seam,changeFrame,transitions,Pi.one_apply,inv_one,mul_one,inv_mul_cancel_right]
  rw [mul_assoc (g p.1) (A p)]

theorem magnetic_frame (A : Config n) (g : Sites n) (f : Face n) (p : f.2.1 ≠ f.2.2) :
    route (magneticTwist n) f (changeFrame (transitions n) g A) =
      g f.1 * route (magneticTwist n) f A * (g f.1)⁻¹ := by
  rcases f with ⟨x,i,j⟩
  have t := route_crossing (changeFrame (transitions n) g A) x i j p
  rw [seam_change,plain_frame,unitary_product,unitary_product,route_crossing A x i j p] at t
  apply link_injective
  rw [unitary_product,unitary_product]
  apply mul_left_cancel (a:=crossing (wind x i) (wind x j))
  rw [←t,←mul_assoc,←crossing_center]
  simp only [mul_assoc]

#print axioms XuGap.MagneticGrid.WilsonPatch.transitions
#print axioms XuGap.MagneticGrid.WilsonPatch.magneticTwist
#print axioms XuGap.MagneticGrid.WilsonPatch.unitary_inv
#print axioms XuGap.MagneticGrid.WilsonPatch.link_injective
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_route
#print axioms XuGap.MagneticGrid.WilsonPatch.route_crossing
#print axioms XuGap.MagneticGrid.WilsonPatch.seam_change
#print axioms XuGap.MagneticGrid.WilsonPatch.magnetic_frame

end XuGap.MagneticGrid.WilsonPatch
