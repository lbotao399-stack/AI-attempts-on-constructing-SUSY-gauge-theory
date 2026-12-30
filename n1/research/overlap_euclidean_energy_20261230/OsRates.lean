import OsEntries

/-!
# Regularity of the entries before completing the quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ}

theorem space_regular (r : Regular M h) (u v : Word R) :
    Continuous (fun x => kernel R h u (along M x v)) := by
  simp only [kernel,along,count_shift]
  exact continuous_const.mul (r.continuous_space u v)

theorem time_regular (r : Regular M h) (u v : Word R) :
    Continuous (fun t => kernel R h u (later M t v)) := by
  simp only [kernel,later,count_shift]
  exact continuous_const.mul (r.continuous_time u v)

theorem bounded (r : Regular M h) (u v : Word R) :
    ∃ C : ℝ, ∀ t, ‖kernel R h u (later M t v)‖ ≤ C := by
  obtain ⟨C,d⟩ := r.bounded_pair u v
  let c := internal R u.val * phase (count R u.val + count R v.val)
  refine ⟨‖c‖ * C,?_⟩
  intro t
  simp only [kernel,later,count_shift]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (d t) (norm_nonneg _)

theorem double (r : Regular M h) (t) (u v : Word R) :
    kernel R h (later M t u) (later M t v) = kernel R h u (later M (t+t) v) := by
  rw [time_pair r,later_add]

#print axioms OsReflection.space_regular
#print axioms OsReflection.time_regular
#print axioms OsReflection.bounded
#print axioms OsReflection.double
end OsReflection
