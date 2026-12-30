import OsSplit
import OsDense

/-!
# The action of every nonnegative Euclidean shift is determined by its ordered word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}

theorem same_shift {P U Q V} (r : Represents M S P U) (s : Represents M S Q V)
    (x : E4) (d : 0 ≤ x 0) (w : Word R) :
    U (x - time (x 0)) (P ⟨x 0,d⟩ (vector S w)) =
    V (x - time (x 0)) (Q ⟨x 0,d⟩ (vector S w)) := by
  obtain ⟨y,ey,hy⟩ := r.2.2.2 x d w
  obtain ⟨z,ez,hz⟩ := s.2.2.2 x d w
  rw [hy,hz,show y = z from Subtype.ext (ey.trans ez.symm)]

theorem same_heat {P U Q V} (r : Represents M S P U) (s : Represents M S Q V) :
    P = Q := by
  letI := S.normed
  letI := S.inner
  letI := S.complete
  funext t
  apply on_span S.dense
  intro w
  have y := same_shift r s (time t) (by rw [time_at_zero];exact t.property) w
  have j : (⟨time t 0,by rw [time_at_zero];exact t.property⟩ : ℝ≥0) = t :=
    NNReal.eq (time_at_zero t)
  rw [j,time_at_zero,sub_self,r.1.trans_zero,s.1.trans_zero] at y
  exact y

theorem same_space {P U Q V} (r : Represents M S P U) (s : Represents M S Q V)
    (x : tangent) (v : S.H) : U x v = V x v := by
  letI := S.normed
  letI := S.inner
  letI := S.complete
  let A := (U x).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (V x).toContinuousLinearEquiv.toContinuousLinearMap
  have eq : A = B := by
    apply on_span S.dense
    intro w
    have z : x.val 0 = 0 := x.property
    have y := same_shift r s x.val z.ge w
    have j : (⟨x.val 0,z.ge⟩ : ℝ≥0) = 0 := NNReal.eq z
    rw [j,z,time_zero,sub_zero,r.1.heat.zero,s.1.heat.zero,ContinuousLinearMap.one_apply] at y
    exact y
  exact DFunLike.congr_fun eq v

#print axioms OsReflection.same_shift
#print axioms OsReflection.same_heat
#print axioms OsReflection.same_space
end OsReflection
