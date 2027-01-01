import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! Derivative norm of an ordered noncommutative product at a point.
All zero-order factors have norm≤1; derivative growth is polynomial
in the actual number of occurrences, not an exponential count.
This is a generic bounded-product receiver, for later real compact
SU2 physical path matrices. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff
variable {X A:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedRing A][NormedAlgebra ℝ A][NormOneClass A]

def rawTopNativeOrderedFunctionProduct432(fs:List (X→A))(x:X):A:=
  (fs.map (fun f=>f x)).prod

theorem rawTopNativeOrderedFunctionProductContDiff432(fs:List (X→A))
    (hf:∀f∈fs,ContDiff ℝ 3 f):ContDiff ℝ 3 (rawTopNativeOrderedFunctionProduct432 fs):=by
  induction fs with
  | nil=>exact contDiff_const
  | cons f fs ih=>
    have h1:=hf f (by simp)
    have h2:=ih (fun g hg=>hf g (by simp [hg]))
    exact h1.mul h2

theorem rawTopNativeOrderedProductDerivativePrice432(fs:List (X→A))(x:X)(D:ℝ)(hD:0≤D)
    (hf:∀f∈fs,ContDiff ℝ 3 f)
    (hB:∀f∈fs,∀k:ℕ,k≤3→‖iteratedFDeriv ℝ k f x‖≤D^k)
    (k:ℕ)(hk:k≤3):
    ‖iteratedFDeriv ℝ k (rawTopNativeOrderedFunctionProduct432 fs) x‖≤((fs.length:ℝ)*D)^k:=by
  induction fs generalizing k with
  | nil=>
    have he:rawTopNativeOrderedFunctionProduct432 ([]:List (X→A))=(fun _=>1):=rfl
    rw [he]
    simp only [List.length_nil,Nat.cast_zero]
    by_cases hk0:k=0
    · subst k; simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hk0]
      simp [hk0]
  | cons f fs ih=>
    have hf1:=hf f (by simp)
    have hf2:∀g∈fs,ContDiff ℝ 3 g:=fun g hg=>hf g (by simp [hg])
    have hg:=rawTopNativeOrderedFunctionProductContDiff432 fs hf2
    have hB1:∀j:ℕ,j≤3→‖iteratedFDeriv ℝ j f x‖≤D^j:=fun j hj=>hB f (by simp) j hj
    have hB2:∀g∈fs,∀j:ℕ,j≤3→‖iteratedFDeriv ℝ j g x‖≤D^j:=fun g hg j hj=>hB g (by simp [hg]) j hj
    have he:rawTopNativeOrderedFunctionProduct432 (f::fs)=(fun y=>f y*rawTopNativeOrderedFunctionProduct432 fs y):=rfl
    rw [he]
    simp only [List.length_cons]
    refine (norm_iteratedFDeriv_mul_le hf1 hg x (show (k:ℕ∞ω)≤3 by exact_mod_cast hk)).trans ?_
    calc
      _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*D^i*((fs.length:ℝ)*D)^(k-i):=by
        apply Finset.sum_le_sum
        intro i hi
        have hil:i≤k:=by simpa using hi
        have hb:=ih hf2 hB2 (k-i) (by omega)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hB1 i (hil.trans hk)) (by positivity))
          hb (norm_nonneg _) (by positivity)
      _=(D+(fs.length:ℝ)*D)^k:=by
        simpa [mul_assoc,mul_comm,mul_left_comm] using (add_pow D ((fs.length:ℝ)*D) k).symm
      _=(((fs.length+1:ℕ):ℝ)*D)^k:=by push_cast;ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOrderedProductDerivativePrice432
