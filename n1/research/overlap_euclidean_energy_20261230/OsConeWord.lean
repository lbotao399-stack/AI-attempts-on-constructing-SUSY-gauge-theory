import OsConeClaim
import OsSplit

/-!
# Positive Euclidean shifts preserve the cone after the support enters it
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {c : ℝ}

theorem shifted_point (x : E4) (s : ℝ) :
    conePoint c (time s + x) ↔ c * ‖x - time (x 0)‖ < s + x 0 := by
  unfold conePoint
  rw [PiLp.add_apply,time_at_zero,time_add,add_sub_add_left_eq_sub]

theorem in_cone_later (M : Motion R) (w : Word R) (s : ℝ≥0)
    (h : ∀ a ∈ w.val, ∀ x ∈ R.foot a, c * ‖x - time (x 0)‖ < s + x 0) :
    InCone c (later M s w) := by
  intro b m y p
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  rw [M.foot] at p
  obtain ⟨x,e,rfl⟩ := p
  exact (shifted_point _ _).mpr (h a j x e)

theorem heat_later {P U} (r : Represents M S P U) (s : ℝ≥0) (w : Word R) :
    P s (vector S w) = vector S (later M s w) := by
  letI := S.normed
  letI := S.inner
  letI := S.complete
  have p : 0 ≤ time s 0 := by rw [time_at_zero];exact s.property
  obtain ⟨y,k,m⟩ := r.2.2.2 (time s) p w
  have z : (⟨time s 0,p⟩ : ℝ≥0) = s := NNReal.eq (time_at_zero s)
  rw [z,time_at_zero,sub_self,r.1.trans_zero] at m
  rw [m,show y = later M s w from Subtype.ext k]

#print axioms OsReflection.shifted_point
#print axioms OsReflection.in_cone_later
#print axioms OsReflection.heat_later
end OsReflection
