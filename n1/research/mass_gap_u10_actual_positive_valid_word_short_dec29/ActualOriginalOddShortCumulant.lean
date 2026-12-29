import XuGap.ActualCommonRNBoundedSlabShort
noncomputable section
open Filter Topology
namespace XuGap
set_option maxHeartbeats 1000000
/-- Exact signed moment/cumulant composition for the original four odd
labels. Since singleton and odd-cardinality cumulants vanish, the
three pair partitions and the connected four-label term exhaust it.
The ordering sign stays attached to its original partition. -/
theorem actualOriginalOddShortFourCumulant_error
    (a b:Fin 6→ℂ) (A B:ℂ) (sgn:Fin 3→ℂ)
    (hsgn:∀ i,‖sgn i‖≤1)
    (r e:ℝ) (hr:0≤r) (he:0≤e)
    (ha:∀ i,‖a i-b i‖≤e) (hb:∀ i,‖b i‖≤r)
    (hAB:‖A-B‖≤e):
    ‖(A+∑ i:Fin 3,sgn i*a (⟨2*i.val,by omega⟩:Fin 6)*a (⟨2*i.val+1,by omega⟩:Fin 6))-
      (B+∑ i:Fin 3,sgn i*b (⟨2*i.val,by omega⟩:Fin 6)*b (⟨2*i.val+1,by omega⟩:Fin 6))‖≤
      e+3*(e*(2*r+e)):=by
  have hA(i:Fin 6):‖a i‖≤r+e:=by
    calc
      ‖a i‖=‖(a i-b i)+b i‖:=by ring_nf
      _≤‖a i-b i‖+‖b i‖:=norm_add_le _ _
      _≤r+e:=by linarith [ha i,hb i]
  rw [add_sub_add_comm,←Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add hAB ?_)
  calc
    ‖∑ i:Fin 3,(sgn i*a (⟨2*i.val,by omega⟩:Fin 6)*a (⟨2*i.val+1,by omega⟩:Fin 6)-
      sgn i*b (⟨2*i.val,by omega⟩:Fin 6)*b (⟨2*i.val+1,by omega⟩:Fin 6))‖
      ≤∑ i:Fin 3,‖sgn i*a (⟨2*i.val,by omega⟩:Fin 6)*a (⟨2*i.val+1,by omega⟩:Fin 6)-
      sgn i*b (⟨2*i.val,by omega⟩:Fin 6)*b (⟨2*i.val+1,by omega⟩:Fin 6)‖:=norm_sum_le _ _
    _≤∑ _i:Fin 3,e*(2*r+e):=by
      apply Finset.sum_le_sum
      intro i _
      let j:Fin 6:=⟨2*i.val,by omega⟩
      let k:Fin 6:=⟨2*i.val+1,by omega⟩
      change ‖sgn i*a j*a k-sgn i*b j*b k‖≤e*(2*r+e)
      rw [show sgn i*a j*a k-sgn i*b j*b k=sgn i*((a j-b j)*a k+b j*(a k-b k)) by ring]
      rw [norm_mul]
      calc
        _≤1*‖(a j-b j)*a k+b j*(a k-b k)‖:=mul_le_mul_of_nonneg_right (hsgn i) (norm_nonneg _)
        _≤1*(‖(a j-b j)*a k‖+‖b j*(a k-b k)‖):=mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_one
        _≤1*(e*(r+e)+r*e):=by
          simp only [norm_mul,one_mul]
          exact add_le_add (mul_le_mul (ha j) (hA k) (norm_nonneg _) he)
            (mul_le_mul (hb j) (ha k) (norm_nonneg _) hr)
        _=e*(2*r+e):=by ring
    _=3*(e*(2*r+e)):=by simp
#print axioms actualOriginalOddShortFourCumulant_error
end XuGap
