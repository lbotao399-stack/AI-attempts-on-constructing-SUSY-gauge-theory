import EbDDifference
import EbDError

/-! The time identity uses only a limit of scalar coefficients at shifted words. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
namespace WordShift

theorem atomic_time : AtomicClaim := by
  intro T B I C E K s d
  obtain ⟨t,p,q,u⟩ := d
  refine ⟨fun i n => diffWord C (t n) i,?_,?_⟩
  · intro i k
    have r := q.mul_const ‖(T.U.energy 2 (T.U.energy k (E i)) : T.H)‖
    rw [zero_mul] at r
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) r
    simp only [diff_read s i (p n)]
    exact error_energy B (p n) (E i) k
  · intro V f i j
    simp only [diff_entry]
    exact u V f i j

#print axioms WordShift.atomic_time
end WordShift
