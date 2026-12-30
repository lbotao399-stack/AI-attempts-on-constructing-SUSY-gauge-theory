import LoDifferential
import LoGEnd

/-!
# First derivatives of the local real orbits supply the analytic continuation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst

theorem real_axis (T : Theory) (G : ℝ → T.H) (t : ℝ) :
    continuation T G t = G t := by
  simp [continuation,boost_zero]

theorem imaginary_axis (T : Theory) (G : ℝ → T.H) (t : ℝ) :
    continuation T G (-(t:ℂ)*Complex.I) = T.U.lor (boost t) (G 0) := by
  simp [continuation]

theorem extension : ExtensionClaim := by
  intro T K F h
  refine ⟨h.1,fun a => ?_⟩
  obtain ⟨δ,p,G,e,r⟩ := h.2 a
  refine ⟨δ,p,continuation T G,?_,?_⟩
  · intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (derivative (r z.re ((Complex.abs_re_le_norm z).trans_lt hz)).2).differentiableWithinAt
  · intro t k
    rw [real_axis,imaginary_axis,e]
    exact ⟨(r t k).1,rfl⟩

theorem real_group : RealGroup := by
  intro T K ι v F h d r
  exact LorentzGerm.group (v := v) (F := F) h ⟨d,fun i => ⟨(r i).1,extension (r i).2⟩⟩

#print axioms LorentzFirst.real_axis
#print axioms LorentzFirst.imaginary_axis
#print axioms LorentzFirst.extension
#print axioms LorentzFirst.real_group
end LorentzFirst
