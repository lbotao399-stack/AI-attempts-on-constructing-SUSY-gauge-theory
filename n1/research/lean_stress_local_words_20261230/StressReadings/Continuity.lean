import StressReadings.Density

/-! Continuity in the test and linear extension in the label. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
theorem field_zero_continuous (hf : Fields T) (V : T.L) (v : T.U.smooth) :
    Continuous fun h => (T.field V h v : T.H) := by
  simpa only [GoT.Point.energy_zero] using field_cont hf V 0 v

/-- The unbounded wall is moved to the other smooth vector before taking a limit. -/
theorem defect_continuous (hf : Fields T) (n : ℕ) (ν : Fin 4) (V : T.L) (v w : T.U.smooth) :
    Continuous fun h => ⟪(w : T.H), (defect T n ν V h v : T.H)⟫_ℂ := by
  obtain ⟨B, hB⟩ := diff_adj hf n ν
  have e (h : Test) :
      ⟪(w : T.H), (defect T n ν V h v : T.H)⟫_ℂ =
      ⟪(B w : T.H), (T.field V h v : T.H)⟫_ℂ -
        ⟪(w : T.H), (T.field V h (diff T n ν v) : T.H)⟫_ℂ := by
    change ⟪(w : T.H), ((diff T n ν (T.field V h v) - T.field V h (diff T n ν v) :
      T.U.smooth) : T.H)⟫_ℂ = _
    rw [Submodule.coe_sub, inner_sub_right, hB]
  simp_rw [e]
  exact (continuous_const.inner (field_zero_continuous hf V v)).sub
    (continuous_const.inner (field_zero_continuous hf V _))

theorem defect_closure (hf : Fields T) (n : ℕ) (ν : Fin 4) (V : T.L)
    {D : Set Test} (hz : ∀ h ∈ D, defect T n ν V h = 0) {f : Test} (h : f ∈ closure D) :
    defect T n ν V f = 0 := by
  refine LinearMap.ext fun v => ortho hf _ fun w _ => ?_
  exact closure_minimal (t := {g | ⟪(w : T.H), (defect T n ν V g v : T.H)⟫_ℂ = 0})
    (fun g hg => by change ⟪_, (defect T n ν V g v : T.H)⟫_ℂ = 0; rw [hz g hg]; simp)
    (isClosed_eq (defect_continuous hf n ν V v w) continuous_const) h

theorem defect_span (n : ℕ) (ν : Fin 4) (h : Test) {B : Set T.L}
    (hz : ∀ V ∈ B, defect T n ν V h = 0) {V : T.L} (hV : V ∈ Submodule.span ℂ B) :
    defect T n ν V h = 0 := by
  induction hV using Submodule.span_induction with
  | mem b hb => exact hz b hb
  | zero => simp [defect, ad_apply]
  | add V W _ _ x y =>
    simp only [defect, ad_apply] at *
    simp only [map_add, LinearMap.add_apply, mul_add, add_mul, add_sub_add_comm, x, y, add_zero]
  | smul c V _ x =>
    simp only [defect, ad_apply] at *
    rw [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, x, smul_zero]

#print axioms StressReadings.field_zero_continuous
#print axioms StressReadings.defect_continuous
#print axioms StressReadings.defect_closure
#print axioms StressReadings.defect_span

end StressReadings
