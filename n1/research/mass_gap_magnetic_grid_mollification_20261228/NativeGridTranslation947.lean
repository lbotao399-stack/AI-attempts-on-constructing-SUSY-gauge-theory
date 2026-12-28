import XuGap.NativeGridIntegerShift947
namespace XuGap.NativeGridTranslation947
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947 XuGap.NativeGridShiftEnergy947
open XuGap.NativeGridIntegerShift947
variable {E:Type*} [NormedAddCommGroup E]

def latticeEdgeEnergy (n:ℕ) (hn:0<n) (i:Fin 4) (v:Site n→E) : ℝ :=
  ∑ j:Site n,‖v (nextSite n hn i j)-v j‖^2

theorem latticeEdgeEnergy_nonneg (n:ℕ) (hn:0<n) (i:Fin 4) (v:Site n→E) :
    0≤latticeEdgeEnergy n hn i v := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

/-- Ordinary one-coordinate discrete telescoping in the literal
periodic lattice, preserving the summed root norm. -/
theorem lattice_shift_energy (n:ℕ) (hn:0<n) (i:Fin 4) (v:Site n→E) (k:ℕ) :
    (∑ j:Site n,‖v (shiftSite n hn i k j)-v j‖^2)≤(k:ℝ)^2*latticeEdgeEnergy n hn i v := by
  induction k with
  | zero => simp [shiftSite_zero]
  | succ k ih =>
    by_cases hk:k=0
    · subst k
      have h (j:Site n) : shiftSite n hn i 1 j=nextSite n hn i j:=rfl
      simp [h,latticeEdgeEnergy]
    have hkp : 0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hk
    have hpt (j:Site n) :
        (k:ℝ)*‖v (shiftSite n hn i (k+1) j)-v j‖^2≤
        ((k:ℝ)+1)*(‖v (shiftSite n hn i k j)-v j‖^2+
          k*‖v (nextSite n hn i (shiftSite n hn i k j))-v (shiftSite n hn i k j)‖^2) := by
      let A := v (shiftSite n hn i k j)-v j
      let B := v (nextSite n hn i (shiftSite n hn i k j))-v (shiftSite n hn i k j)
      have he : v (shiftSite n hn i (k+1) j)-v j=A+B := by
        rw [shiftSite_succ]
        unfold A B
        abel
      rw [he]
      change (k:ℝ)*‖A+B‖^2≤_
      have ht:=norm_add_le A B
      have hs : ‖A+B‖^2≤(‖A‖+‖B‖)^2 := by gcongr
      have hs': (k:ℝ)*‖A+B‖^2≤k*(‖A‖+‖B‖)^2:=mul_le_mul_of_nonneg_left hs hkp.le
      have hsq:=sq_nonneg (‖A‖-(k:ℝ)*‖B‖)
      change (k:ℝ)*‖A+B‖^2≤((k:ℝ)+1)*(‖A‖^2+k*‖B‖^2)
      nlinarith only [hs',hsq]
    have hsum := Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>hpt j)
    simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at hsum
    have hsum' : (∑ j:Site n,‖v (nextSite n hn i (shiftSite n hn i k j))-v (shiftSite n hn i k j)‖^2)=
        latticeEdgeEnergy n hn i v := shiftSite_sum n hn i k (fun j=>‖v (nextSite n hn i j)-v j‖^2)
    rw [hsum'] at hsum
    have hm:=mul_le_mul_of_nonneg_left ih (by positivity : 0≤(k:ℝ)+1)
    apply (mul_le_mul_left hkp).mp
    push_cast
    calc
      _≤(k+1:ℝ)*((∑ j:Site n,‖v (shiftSite n hn i k j)-v j‖^2)+k*latticeEdgeEnergy n hn i v):=hsum
      _≤k*(((k:ℝ)+1)^2*latticeEdgeEnergy n hn i v) := by nlinarith only [hm]

end
end XuGap.NativeGridTranslation947
#print axioms XuGap.NativeGridTranslation947.latticeEdgeEnergy_nonneg
#print axioms XuGap.NativeGridTranslation947.lattice_shift_energy
