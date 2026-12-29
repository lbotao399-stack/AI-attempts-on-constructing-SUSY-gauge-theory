import XuGap.OriginalShortReadHit851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {I J B:Type*}[Fintype I][Fintype J][Fintype B]
/-- Actual link-direction chain rule combines only registered changes.
The common differentiated row budget is not multiplied by the
unaffected lattice volume. -/
theorem originalShortReadHitSum851
    (D:B→Matrix I J ℂ)(w:B→ℂ)(C:ℝ)(h:∀ b,originalShortEntryTotal851 (D b)≤C):
    originalShortEntryTotal851 (fun i j=>∑ b,w b*D b i j)≤C*(∑ b,‖w b‖):=by
  unfold originalShortEntryTotal851
  calc
    _≤∑ i,∑ j,∑ b,‖w b*D b i j‖:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>norm_sum_le _ _
    _=∑ b,∑ i,∑ j,‖w b‖*‖D b i j‖:=by
      simp only [norm_mul]
      rw [Finset.sum_comm]
      -- Move the marked link outside the other endpoint sum.
      rw [show (∑ j,∑ i,∑ b,‖w b‖*‖D b i j‖)=
        ∑ b,∑ i,∑ j,‖w b‖*‖D b i j‖ by
          rw [show (∑ j,∑ i,∑ b,‖w b‖*‖D b i j‖)=
             ∑ j,∑ b,∑ i,‖w b‖*‖D b i j‖ by
               exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm]
    _=∑ b,‖w b‖*originalShortEntryTotal851 (D b):=by
      simp only [originalShortEntryTotal851,Finset.mul_sum]
    _≤∑ b,‖w b‖*C:=
      Finset.sum_le_sum fun b _=>mul_le_mul_of_nonneg_left (h b) (norm_nonneg _)
    _=_:=by rw [←Finset.sum_mul,mul_comm]
#print axioms originalShortReadHitSum851
end
end XuGap.NativeSchwartz
