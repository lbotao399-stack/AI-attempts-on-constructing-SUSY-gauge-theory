import SelectedSector.StationaryRead

/-! The denominator in the running test is the inverse-spacing
logarithm, with the fixed reference spacing retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}
variable (A : Schedule p c)

theorem Schedule.log_limit (d : D) :
    Tendsto (fun t => Real.log (1 / (A.mesh t).spacing)) (c d) atTop := by
  have hs : Tendsto (fun t => (A.mesh t).spacing) (c d) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(A.limit d).1, Eventually.of_forall fun t => (A.mesh t).physical.1⟩
  simpa only [one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hs)

theorem Schedule.xN_formula (u t : K) :
    (A.mesh t).xN A.x =
      (A.x - 11/(3*Real.pi^2) * Real.log (A.mesh u).n₀) +
        11/(3*Real.pi^2) * Real.log (1 / (A.mesh t).spacing) := by
  rw [Mesh.xN, Mesh.log_inverse,(A.constant t u).1]
  ring

theorem Schedule.xN_limit (d : D) (u : K) :
    Tendsto (fun t => (A.mesh t).xN A.x) (c d) atTop := by
  simp_rw [A.xN_formula u]
  exact tendsto_atTop_add_const_left _ _ ((A.log_limit d).const_mul_atTop (by positivity))

theorem Schedule.xN_ratio (d : D) (u : K) :
    Tendsto (fun t => (A.mesh t).xN A.x / Real.log (1 / (A.mesh t).spacing))
      (c d) (𝓝 (11/(3*Real.pi^2))) := by
  have h := ((tendsto_const_nhds
    (x := A.x - 11/(3*Real.pi^2) * Real.log (A.mesh u).n₀)).div_atTop
    (A.log_limit d)).add (tendsto_const_nhds (x := 11/(3*Real.pi^2)))
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [A.xN_formula u,add_div,mul_div_cancel_right₀ _ (A.mesh t).log_pos.ne']

theorem Schedule.radius_ratio (d : D) (u : K) :
    Tendsto (fun t => (A.mesh t).outerRadius A.x / Real.log (1 / (A.mesh t).spacing))
      (c d) (𝓝 0) := by
  have hs : Tendsto (fun t => 1 + Real.log ((A.mesh t).xN A.x)) (c d) atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp (A.xN_limit d u))
  have h := (A.xN_ratio d u).mul (hs.inv_tendsto_atTop.pow 30)
  rw [zero_pow (by decide : 30 ≠ 0),mul_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  simp only [Mesh.outerRadius,Pi.inv_apply,inv_pow]
  ring

#print axioms XuGap.SelectedSector.Schedule.log_limit
#print axioms XuGap.SelectedSector.Schedule.xN_formula
#print axioms XuGap.SelectedSector.Schedule.xN_limit
#print axioms XuGap.SelectedSector.Schedule.xN_ratio
#print axioms XuGap.SelectedSector.Schedule.radius_ratio
end XuGap.SelectedSector
