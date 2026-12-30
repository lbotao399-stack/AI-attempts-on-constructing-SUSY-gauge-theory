import CteClaim
import OsFourEnd

/-!
# Recovery of the strictly positive words along the single Euclidean time axis
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}

theorem shift {P U} (r : Represents M S P U) :
    ∃ C : ℝ≥0 → Word R → Word R,
      (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) ∧
      ∀ t w, P t (vector S w) = vector S (C t w) := by
  letI := S.normed
  letI := S.inner
  letI := S.complete
  have f : ∀ (t : ℝ≥0) (w : Word R), ∃ y : Word R,
      y.val = OsReflection.translate M (time t) w.val ∧ P t (vector S w) = vector S y := by
    intro t w
    have d : 0 ≤ time t 0 := by rw [time_at_zero]; exact t.property
    obtain ⟨y,u,v⟩ := r.2.2.2 (time t) d w
    have j : (⟨time t 0,d⟩ : ℝ≥0) = t := NNReal.eq (time_at_zero t)
    rw [j,time_at_zero,sub_self,r.1.trans_zero] at v
    exact ⟨y,u,v⟩
  choose C c m using f
  exact ⟨C,c,m⟩

#print axioms CommonTime.shift
end CommonTime
