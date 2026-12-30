import Calibration.Moving
import Calibration.Identify

/-! A single nonvanishing limiting sensitivity pins every successful partner. If all sensitivities vanish, the sample no longer depends on the scale after clearance. -/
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
theorem fit_common (hD : resolves J D) (h : follows C K z D i l n)
    {r : ℝ} (hr : Tendsto l atTop (𝓝 r)) (m : ℕ) (u : H) :
    value C K z r⁻¹ i m u = 0 := by
  rw [value_affine P]
  exact find_zero hr ((sensitivity_limit P i m u).comp h.1)
    ((coord_limit P 0 i m u).comp h.1) (fit_limit P hD h m u)

include P in
theorem anchor (hD : resolves J D) (h : pairs C K z D)
    {m : ℕ} {u : H} (hne : sensitivity C K z i m u ≠ 0) :
    let r := ratio (sensitivity C K z i m u) (value C K z 0 i m u)
    ∀ j d v, value C K z r⁻¹ j d v = 0 := by
  intro r j d v
  obtain ⟨l,n₁,n₂,h₁,h₂⟩ := extract h i j
  exact fit_common P hD h₂ (converge P hD h₁ hne) d v

include P in
theorem flat (hz : DenseRange z) (hD : resolves J D) (h : pairs C K z D)
    (hs : ∀ j m u, sensitivity C K z j m u = 0) (j : Test K) (m : ℕ) (u : H) :
    value C K z 0 j m u = 0 := by
  obtain ⟨l,n,_,hn,_⟩ := extract h j j
  refine tendsto_nhds_unique ((coord_limit P 0 j m u).comp hn.1) ?_
  refine (moving_limit P hD hn m u).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hn.1).eventually
    (eventually_gt_atTop (clearance (z j.2.2.2)))] with p hp
  simp only [Function.comp_apply,coord,null_scale P hz hs j (l p) hp]

include P in
theorem match_values (hz : DenseRange z) (hD : resolves J D) (h : pairs C K z D) :
    ∃ κ : ℝ, ∀ i m u, value C K z κ i m u = 0 := by
  by_cases hs : ∀ j m u, sensitivity C K z j m u = 0
  · exact ⟨0,flat P hz hD h hs⟩
  push_neg at hs
  obtain ⟨j,m,u,hu⟩ := hs
  exact ⟨_,anchor P hD h hu⟩

#print axioms XuGap.Calibration.fit_common
#print axioms XuGap.Calibration.anchor
#print axioms XuGap.Calibration.flat
#print axioms XuGap.Calibration.match_values

end XuGap.Calibration
