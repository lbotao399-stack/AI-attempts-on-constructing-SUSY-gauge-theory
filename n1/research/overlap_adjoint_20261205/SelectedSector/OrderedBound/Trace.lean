import OrderedBound.Pivot

/-! Expose the first contracted pair as two ordered rows. Summing its first index exactly restores that pair. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N r : ℕ} (h : 0+(r+1)*2=N) (A : Matrix (Fin N) (Fin N) ℂ)

include h in
theorem less : 2+r*2=N := by omega

def two (i : Fin N) : Fin 2 → Fin N → ℂ := ![Pi.single i 1,A i]

theorem pair_first (t : Fin 2) :
    blocks (less h) (.inl t) = blocks h (.inr (0,t)) :=
  Fin.ext (by simp [source_val,pair_val])

theorem pair_later (j : Fin r) (t : Fin 2) :
    blocks h (.inr (j.succ,t)) = blocks (less h) (.inr (j,t)) :=
  Fin.ext (by rw [pair_val,pair_val,Fin.val_succ]; omega)

theorem expose (π : Perm (Fin N)) :
    ∑ i, sources (less h) (two A i) π =
      A (π (blocks h (.inr (0,0)))) (π (blocks h (.inr (0,1)))) := by
  simp [sources,two,Fin.prod_univ_two,Pi.single_apply,pair_first h]

theorem recombine (π : Perm (Fin N)) :
    ∑ i, (((Perm.sign π : ℤ):ℂ) * sources (less h) (two A i) π *
        pairs (less h) A π) =
      ((Perm.sign π : ℤ):ℂ) * pairs h A π := by
  rw [← Finset.sum_mul,← Finset.mul_sum,expose h]
  unfold pairs
  rw [Fin.prod_univ_succ (n:=r)]
  simp only [pair_later h,mul_assoc]

end

/-! The original empty word is the exact average of two-source words. The divisor ratio is the number of physical slots, with no inverse of the matrix. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N r : ℕ} (h : 0+(r+1)*2=N) (A : Matrix (Fin N) (Fin N) ℂ)

theorem trace_sum (f : Fin 0 → Fin N → ℂ) :
    ∑ i, sum (less h) A (two A i) = sum h A f := by
  unfold sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [recombine h]
  simp [sources]

include h in
theorem scale : divisor (r+1) = (N:ℂ) * divisor r := by
  rw [← h]
  simp only [divisor,Nat.factorial_succ,pow_succ]
  push_cast
  ring

include h in
theorem trace (f : Fin 0 → Fin N → ℂ) :
    ∑ i, orderedWord N 2 A (two A i) = (N:ℂ) * orderedWord N 0 A f := by
  simp_rw [read (less h),read h]
  rw [← Finset.sum_div,trace_sum h A f,scale h]
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := divisor_ne r
  field_simp

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.less
#print axioms XuGap.OrderedBound.two
#print axioms XuGap.OrderedBound.pair_first
#print axioms XuGap.OrderedBound.pair_later
#print axioms XuGap.OrderedBound.expose
#print axioms XuGap.OrderedBound.recombine
#print axioms XuGap.OrderedBound.trace_sum
#print axioms XuGap.OrderedBound.scale
#print axioms XuGap.OrderedBound.trace
