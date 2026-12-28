import LocalBounds.OddTest

/-!
Use the physical rotation preceding the boost to align the window
with the north axis in the angular estimate. The original transfer
test and the final projected column keep their physical coordinates.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)


theorem Compose.turn_boost (R : Spatial ≃ₗᵢ[ℝ] Spatial) (n : Spatial) (u : ℝ) (p : Four) :
    boost (R n) u (turn R p) = turn R (boost n u p) := by
  simp only [boost,turn,LinearIsometryEquiv.inner_map_map,map_add,map_smul]

theorem Compose.aligned_window (R : Spatial ≃ₗᵢ[ℝ] Spatial) (L e : ℝ) :
    turn R ⁻¹' (boost (R Timelike.north) (1/e) ⁻¹' (Spectral.timelike ∩ low (L*e))) =
      timelikeRegion L e := by
  ext p
  simp only [mem_preimage,turn_boost,timelikeRegion,mem_inter_iff,Spectral.timelike,low,
    mem_setOf_eq]
  simp only [turn,LinearIsometryEquiv.norm_map]

theorem Compose.axes_unit (R : Spatial ≃ₗᵢ[ℝ] Spatial) :
    ‖R Timelike.north‖ = 1 := (R.norm_map _).trans north_unit

def Compose.axisOrbit (B : Boosts S) (A : Rotations S SU2) (u : SU2) (e : ℝ)
    (x : Momentum) : H ≃ₗᵢ[ℂ] H :=
  (A.V u).trans ((B.V (A.R u Timelike.north) (1/e)).trans
    (S.unitary (Spectral.split (-coordinates ((2*Real.pi) • x)))))

omit [CompleteSpace H] in
theorem Compose.axis_strong (B : Boosts S) (A : Rotations S SU2) (u : SU2) (e : ℝ)
    (v : H) : Continuous (fun x => axisOrbit B A u e x v) :=
  (S.strong _).comp (Spectral.split.continuous.comp
    (coordinates.continuous.comp (continuous_const.smul continuous_id)).neg)

omit [CompleteSpace H] in
theorem Compose.axis_local (A : Rotations S SU2) (u : SU2)
    {ψ adj : H} {r : ℝ} (h : shellLocal A ψ adj r) :
    shellLocal A (A.V u⁻¹ ψ) (A.V u⁻¹ adj) r := by
  intro g k x y hxy
  rw [← A.mul,← A.mul,← A.mul,← A.mul]
  exact h _ _ _ _ hxy

theorem Compose.axis_projection (g : Generators m) (B : Boosts S) (A : Rotations S SU2)
    (action : ∀ x, m.U x = S.U (-x)) (u : SU2) {e : ℝ} (he : 0 < e)
    (v : H) (x : Momentum) :
    physicalProj m Spectral.timelike
      (s.P e (m.U (coordinates ((2*Real.pi) • x)) (B.V (A.R u Timelike.north) (1/e) v))) =
    axisOrbit B A u e x (S.proj (timelikeRegion 1 e) (A.V u⁻¹ v)) := by
  let n := A.R u Timelike.north
  have hm : MeasurableSet (low e) := measurableSet_le measurable_fst measurable_const
  have hc : Continuous (boost n (1/e)) := by unfold boost; fun_prop
  have ht := hc.measurable (meas_timelike.inter hm)
  have rot : S.proj (boost n (1/e) ⁻¹' (Spectral.timelike ∩ low e)) v =
      A.V u (S.proj (timelikeRegion 1 e) (A.V u⁻¹ v)) := by
    have hv : A.V u (A.V u⁻¹ v) = v := by rw [← A.mul,mul_inv_cancel,A.unit]
    have hi := A.projection u (A.V u⁻¹ v) ht
    rw [hv,show turn (A.R u) ⁻¹' (boost n (1/e) ⁻¹' (Spectral.timelike ∩ low e)) =
      timelikeRegion 1 e by simpa only [one_mul] using aligned_window (A.R u) 1 e] at hi
    exact hi
  rw [physical_projection action meas_timelike,physical_cut g B action he.le,Model.P,
    action,Model.U,S.inter meas_timelike hm,S.comm (meas_timelike.inter hm),
    B.projection (axes_unit (A.R u)) (one_div_pos.mpr he) _ (meas_timelike.inter hm),rot]
  rfl

#print axioms XuGap.Compose.turn_boost
#print axioms XuGap.Compose.aligned_window
#print axioms XuGap.Compose.axes_unit
#print axioms XuGap.Compose.axis_strong
#print axioms XuGap.Compose.axis_local
#print axioms XuGap.Compose.axis_projection
end XuGap
