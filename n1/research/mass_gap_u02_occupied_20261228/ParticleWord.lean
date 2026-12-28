import XuGap.PairFrame
import XuGap.ParticleVacuum

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The exterior word of an ordered list of particle creators
-/

variable {n : ℕ} {P : Op n} {V : Ket (Slot n)} {l : List (Test (Slot n))}

def particleWord (l : List (Test (Slot n))) : Mode (Slot n) := actWord (create n) l

theorem particle_cons (u : Test (Slot n)) (l : List (Test (Slot n))) (V : Ket (Slot n)) :
    particleWord (u::l) V = create n u (particleWord l V) := rfl

theorem word_full (V : Ket (Slot n)) (u : Test (Slot n)) (h : u ∈ l) :
    create n u (particleWord l V) = 0 := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons v l ih =>
    rw [particle_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact give_twice _ _
    · exact stay_full _ _ _ (ih h)

theorem word_span (V : Ket (Slot n)) (u : Test (Slot n)) (h : u ∈ rowSpan l) :
    create n u (particleWord l V) = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => exact word_full V x hx
  | zero => rw [map_zero,LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add,LinearMap.add_apply,hx,hy,add_zero]
  | smul c x _ hx => rw [map_smul,LinearMap.smul_apply,hx,smul_zero]

theorem word_empty (f : Test (Slot n)) (h : destroy n f V = 0)
    (t : ∀ v ∈ l, v ⬝ᵥ f = 0) : destroy n f (particleWord l V) = 0 := by
  induction l with
  | nil => exact h
  | cons u l ih =>
    rw [particle_cons,take_give,t u List.mem_cons_self,zero_smul,
      ih (fun v hv => t v (List.mem_cons_of_mem u hv)),map_zero,sub_zero]

theorem inSpace.orthogonal {v : Test (Slot n)} (i : inSpace P v) (f : Test (Slot n)) :
    v ⬝ᵥ (f ᵥ* (1-P)) = 0 := by
  rw [dotProduct_comm,← Matrix.dotProduct_mulVec,← Matrix.vecMul_transpose,
    Matrix.transpose_sub,Matrix.transpose_one,Matrix.vecMul_sub,Matrix.vecMul_one,
    show v ᵥ* Pᵀ = v from i,sub_self,dotProduct_zero]

variable [NeZero n]

theorem paired_filled (h : PairedFrame P l) (t : EmptyState V) :
    Filled P (particleWord (pairedRows l) V) where
  empty f := word_empty _ (t.vacuum _) (fun v hv => (h.frame.inside v hv).orthogonal f)
  full f := word_span _ _ (h.spans f)

#print axioms XuGap.OriginalMeasure.Occupied.particle_cons
#print axioms XuGap.OriginalMeasure.Occupied.word_full
#print axioms XuGap.OriginalMeasure.Occupied.word_span
#print axioms XuGap.OriginalMeasure.Occupied.word_empty
#print axioms XuGap.OriginalMeasure.Occupied.inSpace.orthogonal
#print axioms XuGap.OriginalMeasure.Occupied.paired_filled

end XuGap.OriginalMeasure.Occupied
