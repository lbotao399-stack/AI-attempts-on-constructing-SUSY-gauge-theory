import LatticeGap.FilledWeightNineHalvesMixed
/-! Actual two-derivative backtracking contacts, n>2. Site-diagonal
inverse charge remains the original finite native contact. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1WilsonFrameU01
namespace LatticeGap.FilledWeightFive
open FilledCentered
variable {n : ℕ} [NeZero n]

theorem advance_twice_ne (hn : 2 < n) (x : Site n) (μ : Fin 4) :
    advance (advance x μ) μ ≠ x := by
  have hv : coord (advance (advance x μ) μ) μ = coord x μ + 2 := by
    fin_cases μ <;> simp [advance,coord] <;> ring
  intro h
  rw [h] at hv
  have e := congrArg Fin.val hv
  simp only [Fin.val_add] at e
  have htwo : (2 : Fin n).val = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt hn
  rw [htwo] at e
  have hx := (coord x μ).isLt
  by_cases hlt : (coord x μ).val + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at e
    omega
  · have hl : (coord x μ).val + 2 < 2*n := by omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show (coord x μ).val+2-n<n by omega)] at e
    omega

theorem shift_sq_same_site_zero (hn : 2 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1 = j.1) : (shift U μ * shift U μ) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.1 = advance i.1 μ
  · have hj : j.1 ≠ advance k.1 μ := by
      rw [hk,←h]
      exact Ne.symm (advance_twice_ne hn _ _)
    simp [shift,hj]
  · simp [shift,hk]

theorem star_shift_sq_same_site_zero (hn : 2 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1 = j.1) : (star (shift U μ) * star (shift U μ)) i j = 0 := by
  rw [←star_mul,Matrix.star_apply,shift_sq_same_site_zero hn U μ j i h.symm]
  simp

theorem diff_sq_same_site (hn : 2 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1=j.1) :
    (wilsonDiff U μ * wilsonDiff U μ) i j = -(1/2:ℂ) * (1 : Op n) i j := by
  simp only [wilsonDiff,smul_mul_assoc,mul_smul_comm,smul_smul,sub_mul,mul_sub,
    actual_shift_unitaryL,actual_shift_unitaryR,Matrix.smul_apply,Matrix.sub_apply,
    shift_sq_same_site_zero hn U μ i j h,star_shift_sq_same_site_zero hn U μ i j h]
  simp only [Matrix.neg_apply, smul_eq_mul]
  ring

theorem shift_real_transpose (U : Config n) (μ : Fin 4) :
    (shift U μ).transpose = star (shift U μ) := by
  ext i j
  change shift U μ j i = star (shift U μ j i)
  unfold shift
  split
  · unfold spinSeam
    split <;> simp
  · simp

theorem diff_transpose (U : Config n) (μ : Fin 4) :
    (wilsonDiff U μ).transpose = -wilsonDiff U μ := by
  rw [wilsonDiff,Matrix.transpose_smul,Matrix.transpose_sub,shift_real_transpose]
  have h : (star (shift U μ)).transpose = shift U μ := by
    rw [←shift_real_transpose,Matrix.transpose_transpose]
  rw [h,←smul_neg,neg_sub]

theorem diff_charge_commute (U : Config n) (μ : Fin 4) :
    Commute (charge (n:=n)) (wilsonDiff U μ) := by
  have h : charge (n:=n) * shift U μ = shift U μ * charge := liftSpin_shift_commute chargeSpin U μ
  have hs' : (charge (n:=n)) * star (shift U μ) = star (shift U μ) * charge := by
    calc
      _ = (star (shift U μ) * shift U μ) * charge * star (shift U μ) := by
        rw [actual_shift_unitaryL,one_mul]
      _ = star (shift U μ) * (shift U μ * charge) * star (shift U μ) := by simp only [mul_assoc]
      _ = star (shift U μ) * (charge * shift U μ) * star (shift U μ) := by rw [←h]
      _ = star (shift U μ) * charge := by
        simp [mul_assoc,actual_shift_unitaryR U μ]
  unfold Commute SemiconjBy
  simp only [wilsonDiff,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h,hs']

omit [NeZero n] in
theorem contact_rows_eq (F G : Op n) (i j : Slot n) :
    fineContact (F i) (G j) = (F * (-(charge (n:=n))) * G.transpose) i j := by
  unfold fineContact XuGap.ActualFilledCenteredNative948.fineContact
  simp only [Matrix.mul_apply,Matrix.neg_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem diff_sq_charge_same_site (hn : 2 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1=j.1) :
    ((wilsonDiff U μ * wilsonDiff U μ) * charge (n:=n)) i j =
      -(1/2:ℂ) * charge i j := by
  have he : ((wilsonDiff U μ * wilsonDiff U μ) * charge (n:=n)) i j =
      (((-(1/2:ℂ)) • (1 : Op n)) * charge (n:=n)) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.1 = j.1
    · rw [diff_sq_same_site hn U μ i k (h.trans hk.symm),Matrix.smul_apply,smul_eq_mul]
    · have hch : charge (n:=n) k j = 0 := by simp [charge,liftSpin,hk]
      simp [hch]
  rw [he,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]

theorem same_dir_contact (hn : 2 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1=j.1) :
    fineContact (wilsonDiff U μ i) (wilsonDiff U μ j) =
      (1/2:ℂ) * (-charge (n:=n) i j) := by
  rw [contact_rows_eq,diff_transpose]
  have hc : charge (n:=n)*wilsonDiff U μ = wilsonDiff U μ*charge :=
    diff_charge_commute U μ
  have he : wilsonDiff U μ * (-(charge (n:=n))) * (-wilsonDiff U μ) =
      (wilsonDiff U μ * wilsonDiff U μ) * charge := by
    simp only [mul_neg,neg_mul,neg_neg,mul_assoc]
    rw [hc]
  rw [he,diff_sq_charge_same_site hn U μ i j h]
  ring

theorem backtrack_unit_contact (hn : 2 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1=j.1) :
    fineContact ((1 : Op n) i) ((wilsonDiff U μ*wilsonDiff U μ) j) =
      -(1/2:ℂ)*(-charge (n:=n) i j) := by
  rw [contact_rows_eq,one_mul,Matrix.transpose_mul,diff_transpose]
  have hc : charge (n:=n)*wilsonDiff U μ = wilsonDiff U μ*charge :=
    diff_charge_commute U μ
  have he : (-(charge (n:=n))) * (-wilsonDiff U μ * -wilsonDiff U μ) =
      -((wilsonDiff U μ * wilsonDiff U μ) * charge) := by
    simp only [neg_mul,mul_neg,neg_neg]
    rw [←mul_assoc,hc,mul_assoc,hc,←mul_assoc]
  rw [he,Matrix.neg_apply,diff_sq_charge_same_site hn U μ i j h]
  ring

#print axioms advance_twice_ne
#print axioms shift_sq_same_site_zero
#print axioms star_shift_sq_same_site_zero
#print axioms diff_sq_same_site
#print axioms shift_real_transpose
#print axioms diff_transpose
#print axioms diff_charge_commute
#print axioms contact_rows_eq
#print axioms diff_sq_charge_same_site
#print axioms same_dir_contact
#print axioms backtrack_unit_contact
end LatticeGap.FilledWeightFive
end
