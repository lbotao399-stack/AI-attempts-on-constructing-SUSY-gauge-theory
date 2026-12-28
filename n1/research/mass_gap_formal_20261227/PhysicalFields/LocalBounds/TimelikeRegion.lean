import LocalBounds.Timelike
import LocalBounds.PhysicalProjection

/-!
A strict timelike cut at energy L e is pulled back by the boost with
parameter 1/e.  This fixes the sign of both light-front coordinates.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {g : Generators m} {e : Continuum.Grading s} {K : Set Four} {d : ℝ}

theorem Compose.north_unit : ‖Timelike.north‖ = 1 := by
  simp [Timelike.north,EuclideanSpace.norm_single]

def Compose.timelikeRegion (L e : ℝ) : Set Four :=
  boost Timelike.north (1/e) ⁻¹' (Spectral.timelike ∩ low (L*e))

theorem Compose.timelike_region_meas (L e : ℝ) : MeasurableSet (timelikeRegion L e) := by
  have hc : Continuous (boost Timelike.north (1/e)) := by
    unfold boost
    fun_prop
  exact hc.measurable (meas_timelike.inter (measurableSet_le measurable_fst measurable_const))

theorem Compose.timelike_region_origin {L e : ℝ} (he : 0 < e) {q : Four}
    (hq : q ∈ timelikeRegion L e) :
    ∃ p : Four, ‖p.2‖ < p.1 ∧ p.1 ≤ L*e ∧
      q.1 + q.2 2 = (p.1 + p.2 2)/e ∧ q.1 - q.2 2 = e*(p.1 - p.2 2) ∧
      q.1^2 - ‖q.2‖^2 = p.1^2 - ‖p.2‖^2 := by
  let p := boost Timelike.north (1/e) q
  have inv : boost Timelike.north e p = q := by
    simpa only [one_div,inv_inv,p] using boost_inverse north_unit (one_div_pos.mpr he) q
  refine ⟨p,hq.1,hq.2,?_⟩
  have hl := light north_unit e p
  rw [inv] at hl
  have hn (a : Spatial) : ⟪Timelike.north,a⟫_ℝ = a 2 := by
    simp [Timelike.north,EuclideanSpace.inner_single_left]
  rw [hn,hn] at hl
  exact ⟨hl.1,hl.2,by rw [← inv,mass_boost north_unit he]⟩

def Compose.boostOrbit (B : Boosts S) (e : ℝ) (x : Momentum) : H ≃ₗᵢ[ℂ] H :=
  (B.V Timelike.north (1/e)).trans (S.unitary (Spectral.split (-x)))

omit [CompleteSpace H] in
theorem Compose.boost_orbit_strong (B : Boosts S) (e : ℝ) (v : H) :
    Continuous (fun x => boostOrbit B e x v) :=
  (S.strong (B.V Timelike.north (1/e) v)).comp (Spectral.split.continuous.comp continuous_neg)

theorem Compose.boost_orbit_project (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) {L e : ℝ} (hL : 0 < L) (he : 0 < e)
    (v : H) (x : Momentum) :
    physicalProj m Spectral.timelike (s.P (L*e) (m.U x (B.V Timelike.north (1/e) v))) =
      boostOrbit B e x (S.proj (timelikeRegion L e) v) := by
  have hm : MeasurableSet (low (L*e)) := measurableSet_le measurable_fst measurable_const
  rw [physical_projection action meas_timelike,physical_cut g B action (mul_pos hL he).le,
    Model.P,action,Model.U,S.inter meas_timelike hm,S.comm (meas_timelike.inter hm),
    B.projection north_unit (one_div_pos.mpr he) _ (meas_timelike.inter hm)]
  rfl

#print axioms XuGap.Compose.north_unit
#print axioms XuGap.Compose.timelike_region_meas
#print axioms XuGap.Compose.timelike_region_origin
#print axioms XuGap.Compose.boost_orbit_strong
#print axioms XuGap.Compose.boost_orbit_project
end XuGap
