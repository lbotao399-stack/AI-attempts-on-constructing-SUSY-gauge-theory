import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
namespace XuGap.NativeSchwartz
noncomputable section
/-- Literal original tree path correction with zero physical root
value. Identical to actualWindowGaugeTreeLift rt path u 0. -/
def originalShortTagPath851 {Site Bond:Type}(path:Site→List Bond)(u:Bond→ℝ)(s:Site):ℝ:=
  ((path s).map u).sum
theorem originalShortTagPathEdge851 {Site Bond:Type}
    (path:Site→List Bond)(u:Bond→ℝ)(s t:Site)(b:Bond)(h:path s=b::path t):
    u b+originalShortTagPath851 path u t-originalShortTagPath851 path u s=0:=by
  simp [originalShortTagPath851,h]
theorem originalShortTagPathRoot851 {Site Bond:Type}
    (path:Site→List Bond)(u:Bond→ℝ)(s:Site)(h:path s=[]):
    originalShortTagPath851 path u s=0:=by simp [originalShortTagPath851,h]
/-- A potential with zero physical roots and zero gradient on the
entire original forest vanishes, independent of period. -/
theorem originalShortTagRootUnique851 {Site Root:Type}
    (edge:Site→Site→Prop)(rt:Site→Root)(root:Root→Site)
    (hpath:∀ x,Relation.ReflTransGen edge x (root (rt x)))
    (φ:Site→ℝ)(hzero:∀ x y,edge x y→φ x=φ y)(hr:∀ r,φ (root r)=0):
    ∀ x,φ x=0:=by
  intro x
  have hh:∀ y,Relation.ReflTransGen edge x y→φ x=φ y:=by
    intro y h
    induction h with
    | refl=>rfl
    | tail _ hxy ih=>exact ih.trans (hzero _ _ hxy)
  exact (hh _ (hpath x)).trans (hr (rt x))
#print axioms originalShortTagPathEdge851
#print axioms originalShortTagPathRoot851
#print axioms originalShortTagRootUnique851
end
end XuGap.NativeSchwartz
