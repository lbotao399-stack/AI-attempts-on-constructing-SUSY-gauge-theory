import OsMotionClaim

/-!
# Positive half-space geometry and the additive action on ordered words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} (M : Motion R)

theorem zero_shift (w : List L) : translate M 0 w = w := by
  simp only [translate,show M.move 0 = id from funext M.zero,List.map_id]

theorem add_shift (x y : E4) (w : List L) :
    translate M x (translate M y w) = translate M (x+y) w := by
  simp only [translate,List.map_map,Function.comp_def,M.add]

theorem time_zero : time 0 = 0 := by
  ext i
  simp [time,EuclideanSpace.single_apply]

theorem time_add (s t : ℝ) : time (s+t) = time s + time t := by
  ext i
  simp only [time,EuclideanSpace.single_apply,PiLp.add_apply]
  split <;> simp

theorem right_shift (x : E4) (d : 0 ≤ x 0) (w : Word R) :
    Right R (translate M x w.val) := by
  refine ⟨M.admits _ _ w.property.1,?_⟩
  intro b k
  obtain ⟨a,e,rfl⟩ := List.mem_map.mp k
  obtain ⟨c,p⟩ := w.property.2 a e
  rw [M.foot]
  refine ⟨c.image (continuous_const.add continuous_id),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact add_pos_of_nonneg_of_pos d (p y hy)

def along (x : tangent) (w : Word R) : Word R :=
  ⟨translate M x w.val,right_shift M x (le_of_eq (Eq.symm x.property)) w⟩

def later (t : ℝ≥0) (w : Word R) : Word R :=
  ⟨translate M (time t) w.val,right_shift M _ (by
    simp [time,EuclideanSpace.single_apply]) w⟩

theorem along_zero (w : Word R) : along M 0 w = w := Subtype.ext (zero_shift M w.val)

theorem later_zero (w : Word R) : later M 0 w = w := by
  apply Subtype.ext
  change translate M (time 0) w.val = w.val
  rw [time_zero,zero_shift]

theorem along_add (x y : tangent) (w : Word R) :
    along M x (along M y w) = along M (x+y) w := Subtype.ext (add_shift M _ _ _)

theorem later_add (s t : ℝ≥0) (w : Word R) :
    later M s (later M t w) = later M (s+t) w := by
  apply Subtype.ext
  change translate M (time s) (translate M (time t) w.val) = translate M (time (s+t : ℝ≥0)) w.val
  rw [add_shift,NNReal.coe_add,time_add]

theorem mixed (x : tangent) (t : ℝ≥0) (w : Word R) :
    along M x (later M t w) = later M t (along M x w) := by
  apply Subtype.ext
  change translate M x (translate M (time t) w.val) =
    translate M (time t) (translate M x w.val)
  rw [add_shift,add_shift,add_comm]

#print axioms OsReflection.zero_shift
#print axioms OsReflection.add_shift
#print axioms OsReflection.time_zero
#print axioms OsReflection.time_add
#print axioms OsReflection.right_shift
#print axioms OsReflection.along
#print axioms OsReflection.later
#print axioms OsReflection.along_zero
#print axioms OsReflection.later_zero
#print axioms OsReflection.along_add
#print axioms OsReflection.later_add
#print axioms OsReflection.mixed
end OsReflection
