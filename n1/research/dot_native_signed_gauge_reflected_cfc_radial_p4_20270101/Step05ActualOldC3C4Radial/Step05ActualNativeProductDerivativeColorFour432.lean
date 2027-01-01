import Step05ActualNativeProductDerivativeFour432

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff
variable {X A:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedRing A][NormedAlgebra ℝ A][NormOneClass A]

theorem rawTopNativeOrderedProductDerivativeColorPriceFour432(fs:List (X→A))(x:X)(D C:ℝ)(hD:0≤D)(hC:0≤C)
    (hf:∀f∈fs,ContDiff ℝ 4 f)
    (hB:∀f∈fs,∀k:ℕ,k≤4→‖iteratedFDeriv ℝ k f x‖≤C*D^k)
    (k:ℕ)(hk:k≤4):
    ‖iteratedFDeriv ℝ k (rawTopNativeOrderedFunctionProduct432 fs) x‖≤C^fs.length*((fs.length:ℝ)*D)^k:=by
  induction fs generalizing k with
  | nil=>
    have he:rawTopNativeOrderedFunctionProduct432 ([]:List (X→A))=(fun _=>1):=rfl
    rw [he]
    simp only [List.length_nil,Nat.cast_zero,pow_zero,one_mul]
    by_cases hk0:k=0
    · subst k; simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hk0]
      simp [hk0]
  | cons f fs ih=>
    have hf1:=hf f (by simp)
    have hf2:∀g∈fs,ContDiff ℝ 4 g:=fun g hg=>hf g (by simp [hg])
    have hg:=rawTopNativeOrderedFunctionProductContDiffFour432 fs hf2
    have hB1:∀j:ℕ,j≤4→‖iteratedFDeriv ℝ j f x‖≤C*D^j:=fun j hj=>hB f (by simp) j hj
    have hB2:∀g∈fs,∀j:ℕ,j≤4→‖iteratedFDeriv ℝ j g x‖≤C*D^j:=fun g hg j hj=>hB g (by simp [hg]) j hj
    have he:rawTopNativeOrderedFunctionProduct432 (f::fs)=(fun y=>f y*rawTopNativeOrderedFunctionProduct432 fs y):=rfl
    rw [he]
    simp only [List.length_cons]
    refine (norm_iteratedFDeriv_mul_le hf1 hg x (show (k:ℕ∞ω)≤4 by exact_mod_cast hk)).trans ?_
    calc
      _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*(C*D^i)*(C^fs.length*((fs.length:ℝ)*D)^(k-i)):=by
        apply Finset.sum_le_sum
        intro i hi
        have hil:i≤k:=by simpa using hi
        have hb:=ih hf2 hB2 (k-i) (by omega)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hB1 i (hil.trans hk)) (by positivity))
          hb (norm_nonneg _) (by positivity)
      _=C^(fs.length+1)*(∑i∈Finset.range (k+1),(k.choose i:ℝ)*D^i*((fs.length:ℝ)*D)^(k-i)):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      _=C^(fs.length+1)*(D+(fs.length:ℝ)*D)^k:=by
        congr 1
        simpa [mul_assoc,mul_comm,mul_left_comm] using (add_pow D ((fs.length:ℝ)*D) k).symm
      _=C^(fs.length+1)*(((fs.length+1:ℕ):ℝ)*D)^k:=by push_cast;ring


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOrderedProductDerivativeColorPriceFour432
