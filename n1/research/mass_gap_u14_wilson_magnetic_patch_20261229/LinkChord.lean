import WilsonPatch.Tent
import HaarVolume

/-!
# A quantitative small-link probability in the fundamental matrix norm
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


open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link)

def chord (u : SU2) := ‖(1:Mat2) - fundamental u‖

theorem chord_inv (u : SU2) : chord u⁻¹ = chord u := by
  have h := chord_left u 1 u⁻¹
  rw [mul_one,mul_inv_cancel,norm_sub_rev] at h
  exact h.symm

theorem chord_sub (u v : SU2) : chord (u⁻¹*v) = ‖fundamental v - fundamental u‖ := by
  have h := chord_left u 1 (u⁻¹*v)
  rw [mul_one,mul_inv_cancel_left,norm_sub_rev] at h
  exact h.symm

theorem chord_prod (u v : SU2) : chord (u*v) ≤ chord u + chord v := by
  have h := chord_left u 1 v
  rw [mul_one] at h
  change ‖fundamental 1-fundamental (u*v)‖ ≤
    ‖fundamental 1-fundamental u‖ + ‖fundamental 1-fundamental v‖
  rw [←h]
  simpa only [dist_eq_norm] using dist_triangle (fundamental 1) (fundamental u) (fundamental (u*v))

theorem chord_conj (g u : SU2) : chord (g*u*g⁻¹) = chord u := by
  have e : traceReal (fundamental (g*u*g⁻¹)) = traceReal (fundamental u) := by
    unfold traceReal
    rw [fund_mul,Matrix.trace_mul_comm,←fund_mul,inv_mul_cancel_left]
  have h : chord (g*u*g⁻¹)^2 = chord u^2 := by
    rw [chord,chord,fundamental_chord_sq,fundamental_chord_sq,e]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def linkPrice (q : ℕ) : ℝ := (8 * (2*(q:ℝ)+1)^3)⁻¹

theorem link_price_pos (q : ℕ) : 0 < linkPrice q := by unfold linkPrice;positivity

theorem tent_count (q : ℕ) (h : 0 < q) : linkPrice q ≤ massTent (4/(q:ℝ)) := by
  have a := haar_count q h 1
  have c : linkPrice q ≤ gaugeHaar.real (linkBall 1 (4/(q:ℝ))) := by
    rw [linkPrice,inv_eq_one_div,div_le_iff₀ (by positivity),mul_comm]
    exact a
  refine c.trans (tent_lower (by positivity) _ (linkBall_open _ _).measurableSet ?_)
  intro u hu
  rw [norm_sub_rev]
  exact le_of_lt (show ‖fundamental u-fundamental 1‖ < _ from hu)

#print axioms XuGap.MagneticGrid.WilsonPatch.chord
#print axioms XuGap.MagneticGrid.WilsonPatch.chord_inv
#print axioms XuGap.MagneticGrid.WilsonPatch.chord_sub
#print axioms XuGap.MagneticGrid.WilsonPatch.chord_prod
#print axioms XuGap.MagneticGrid.WilsonPatch.chord_conj
#print axioms XuGap.MagneticGrid.WilsonPatch.linkPrice
#print axioms XuGap.MagneticGrid.WilsonPatch.link_price_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_count

end XuGap.MagneticGrid.WilsonPatch
