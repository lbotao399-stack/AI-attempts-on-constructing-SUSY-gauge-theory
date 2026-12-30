import Calibration.Pairs

/-! Passing each successful moving fit through any fixed energy cut. Transfer to the fixed time window uses an eventual identity uniform in the fitted parameter. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {K : TensorBasis V} {z : ℕ → Momentum}
variable {D : ℕ → H →L[ℂ] H} {i : Test K} {l : ℕ → ℝ} {n : ℕ → ℕ}

include P in
theorem moving_limit (hD : resolves J D) (h : follows C K z D i l n)
    (m : ℕ) (u : H) :
    Tendsto (fun p => coord C K z (l p)⁻¹ i m u (n p)) atTop (𝓝 0) := by
  have q := through_cut (v:=fun p => entry C (l p)⁻¹ K z i (n p)) hD h.1 h.2 m
  have r := (tendsto_const_nhds (x:=u)).inner (𝕜:=ℂ) q
  rw [inner_zero_right] at r
  refine r.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp h.1).eventually
    (eventually_gt_atTop (clearance (z i.2.2.2)))] with p hp
  dsimp only [entry,coord,observedColumn]
  rw [defect_eq (labels_parity P.label) _ _ _ hp]

include P in
theorem fit_limit (hD : resolves J D) (h : follows C K z D i l n)
    (m : ℕ) (u : H) :
    Tendsto (fun p => (l p:ℂ) * (coord C K z 1 i m u (n p) -
      coord C K z 0 i m u (n p)) + coord C K z 0 i m u (n p)) atTop (𝓝 0) := by
  simpa only [coord_affine] using moving_limit P hD h m u

include P in
theorem converge (hD : resolves J D) (h : follows C K z D i l n)
    {m : ℕ} {u : H} (hne : sensitivity C K z i m u ≠ 0) :
    Tendsto l atTop (𝓝 (ratio (sensitivity C K z i m u) (value C K z 0 i m u))) :=
  force_scale ((sensitivity_limit P i m u).comp h.1) ((coord_limit P 0 i m u).comp h.1)
    hne (fit_limit P hD h m u)

#print axioms XuGap.Calibration.moving_limit
#print axioms XuGap.Calibration.fit_limit
#print axioms XuGap.Calibration.converge

end XuGap.Calibration
