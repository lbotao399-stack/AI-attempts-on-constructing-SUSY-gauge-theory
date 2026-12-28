import XuGap.NativeGridShiftEnergy947
namespace XuGap.NativeGridIntegerShift947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947 XuGap.NativeGridShiftEnergy947
variable {E:Type*} [NormedAddCommGroup E]

def shiftSite (n:ℕ) (hn:0 < n) (i:Fin 4) (k:ℕ) (j:Site n) : Site n :=
  Function.update j i ⟨((j i).val+k)%n,Nat.mod_lt _ hn⟩

theorem shiftSite_zero (n:ℕ) (hn:0 < n) (i:Fin 4) (j:Site n) : shiftSite n hn i 0 j=j := by
  funext r
  by_cases h:r=i
  · subst r
    apply Fin.ext
    simp [shiftSite,Nat.mod_eq_of_lt (j i).isLt]
  · simp [shiftSite,Function.update_of_ne h]

theorem shiftSite_succ (n:ℕ) (hn:0 < n) (i:Fin 4) (k:ℕ) (j:Site n) :
    shiftSite n hn i (k+1) j=nextSite n hn i (shiftSite n hn i k j) := by
  funext r
  by_cases h:r=i
  · subst r
    apply Fin.ext
    simp only [shiftSite,nextSite,Function.update_self]
    rw [Nat.mod_add_mod,←Nat.add_assoc]
  · simp [shiftSite,nextSite,Function.update_of_ne h]

theorem periodicIndex_grid_shift (n:ℕ) (hn:0 < n) (i:Fin 4) (k:ℕ) (x:Position) :
    periodicIndex n hn (shiftCoord i ((k:ℝ)/(n:ℝ)) x)=
      shiftSite n hn i k (periodicIndex n hn x) := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  funext r
  by_cases h:r=i
  · subst r
    apply Fin.ext
    simp only [periodicIndex,shiftCoord,shiftSite,Function.update_self]
    have he : (n:ℝ)*(x i+(k:ℝ)/(n:ℝ))=(n:ℝ)*x i+(k:ℤ) := by
      push_cast
      field_simp
      ring
    rw [he,Int.floor_add_intCast]
    have h0 : 0≤⌊(n:ℝ)*x i⌋ % (n:ℤ) := Int.emod_nonneg _ (show (n:ℤ)≠0 by omega)
    rw [←Int.emod_add_emod]
    rw [←Int.toNat_of_nonneg h0]
    rw [←Int.natCast_add,←Int.natCast_mod,Int.toNat_natCast]
    simp [max_eq_left h0]
  · simp [periodicIndex,shiftCoord,shiftSite,Function.update_of_ne h]

theorem shiftSite_injective (n:ℕ) (hn:0 < n) (i:Fin 4) (k:ℕ) :
    Function.Injective (shiftSite n hn i k) := by
  intro j j' h
  funext r
  have hr:=congrFun h r
  by_cases hri:r=i
  · subst r
    have hval := congrArg Fin.val hr
    simp only [shiftSite,Function.update_self] at hval
    have hmod : (j i).val ≡ (j' i).val [MOD n] :=
      Nat.ModEq.add_right_cancel' k hval
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (j i).isLt,Nat.mod_eq_of_lt (j' i).isLt] using hmod
  · simpa [shiftSite,Function.update_of_ne hri] using hr

theorem shiftSite_sum (n:ℕ) (hn:0 < n) (i:Fin 4) (k:ℕ) (f:Site n→ℝ) :
    ∑ j:Site n,f (shiftSite n hn i k j)=∑ j:Site n,f j := by
  exact Equiv.sum_comp (Equiv.ofBijective _ (⟨shiftSite_injective n hn i k,Finite.injective_iff_surjective.mp (shiftSite_injective n hn i k)⟩)) f

end
end XuGap.NativeGridIntegerShift947
#print axioms XuGap.NativeGridIntegerShift947.shiftSite_zero
#print axioms XuGap.NativeGridIntegerShift947.shiftSite_succ
#print axioms XuGap.NativeGridIntegerShift947.periodicIndex_grid_shift
#print axioms XuGap.NativeGridIntegerShift947.shiftSite_injective
#print axioms XuGap.NativeGridIntegerShift947.shiftSite_sum
