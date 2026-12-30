import LatticeGap.FilledWeightFiveNativeContacts
/-! Actual mixed-direction paths never return to their base site, hence
all corresponding two derivative native contacts vanish. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1WilsonFrameU01
namespace LatticeGap.FilledWeightFive
open FilledCentered
variable {n : ℕ} [NeZero n]

theorem advance_coord_ne (hn : 1 < n) (x : Site n) (μ : Fin 4) :
    coord (advance x μ) μ ≠ coord x μ := by
  have hv : coord (advance x μ) μ = coord x μ + 1 := by
    fin_cases μ <;> simp [advance,coord]
  intro h
  rw [h] at hv
  have e := congrArg Fin.val hv
  simp only [Fin.val_add] at e
  have hone : (1 : Fin n).val = 1 := by simp [Fin.val_one,Nat.mod_eq_of_lt hn]
  rw [hone] at e
  have hx := (coord x μ).isLt
  by_cases hlt : (coord x μ).val+1<n
  · rw [Nat.mod_eq_of_lt hlt] at e; omega
  · have he : (coord x μ).val+1=n := by omega
    rw [he,Nat.mod_self] at e; omega

theorem diff_coordinate_same_zero (hn : 1 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : coord i.1 μ = coord j.1 μ) :
    wilsonDiff U μ i j = 0 := by
  have h1 : ¬ j.1 = advance i.1 μ := by
    intro he
    rw [he] at h
    exact advance_coord_ne hn i.1 μ h.symm
  have h2 : ¬ i.1 = advance j.1 μ := by
    intro he
    rw [he] at h
    exact advance_coord_ne hn j.1 μ h
  simp [wilsonDiff,shift,Matrix.star_apply,h1,h2]

theorem diff_other_coordinate_zero (U : Config n) (μ ν : Fin 4) (hne : μ ≠ ν)
    (i j : Slot n) (h : coord i.1 ν ≠ coord j.1 ν) :
    wilsonDiff U μ i j = 0 := by
  have h1 : ¬ j.1=advance i.1 μ := by
    intro he
    rw [he,advance_coord_other i.1 μ ν hne] at h
    exact h rfl
  have h2 : ¬ i.1=advance j.1 μ := by
    intro he
    rw [he,advance_coord_other j.1 μ ν hne] at h
    exact h rfl
  simp [wilsonDiff,shift,Matrix.star_apply,h1,h2]

theorem mixed_diff_same_site_zero (hn : 1 < n) (U : Config n) (μ ν : Fin 4) (hne : μ ≠ ν)
    (i j : Slot n) (h : i.1=j.1) :
    (wilsonDiff U μ * wilsonDiff U ν) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : coord i.1 μ = coord k.1 μ
  · rw [diff_coordinate_same_zero hn U μ i k hk,zero_mul]
  · have hj : coord k.1 μ ≠ coord j.1 μ := by rw [←h]; exact Ne.symm hk
    rw [diff_other_coordinate_zero U ν μ (Ne.symm hne) k j hj,mul_zero]

theorem mixed_diff_charge_same_site_zero (hn : 1 < n) (U : Config n) (μ ν : Fin 4) (hne : μ ≠ ν)
    (i j : Slot n) (h : i.1=j.1) :
    ((wilsonDiff U μ * wilsonDiff U ν)*charge (n:=n)) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk:k.1=j.1
  · rw [mixed_diff_same_site_zero hn U μ ν hne i k (h.trans hk.symm),zero_mul]
  · have hch : charge (n:=n) k j = 0 := by simp [charge,liftSpin,hk]
    rw [hch,mul_zero]

theorem different_dir_contact_zero (hn : 1 < n) (U : Config n) (μ ν : Fin 4) (hne : μ ≠ ν)
    (i j : Slot n) (h : i.1=j.1) :
    fineContact (wilsonDiff U μ i) (wilsonDiff U ν j) = 0 := by
  rw [contact_rows_eq,diff_transpose]
  have hc : charge (n:=n)*wilsonDiff U ν = wilsonDiff U ν*charge := diff_charge_commute U ν
  have he : wilsonDiff U μ * (-(charge (n:=n))) * (-wilsonDiff U ν) =
      (wilsonDiff U μ * wilsonDiff U ν) * charge := by
    simp only [mul_neg,neg_mul,neg_neg,mul_assoc]
    rw [hc]
  rw [he,mixed_diff_charge_same_site_zero hn U μ ν hne i j h]

theorem mixed_unit_contact_zero (hn : 1 < n) (U : Config n) (μ ν : Fin 4) (hne : μ ≠ ν)
    (i j : Slot n) (h : i.1=j.1) :
    fineContact ((1 : Op n) i) ((wilsonDiff U μ*wilsonDiff U ν) j) = 0 := by
  rw [contact_rows_eq,one_mul,Matrix.transpose_mul,diff_transpose,diff_transpose]
  have hc : charge (n:=n)*wilsonDiff U μ = wilsonDiff U μ*charge := diff_charge_commute U μ
  have hd : charge (n:=n)*wilsonDiff U ν = wilsonDiff U ν*charge := diff_charge_commute U ν
  have he : (-(charge (n:=n))) * (-wilsonDiff U ν * -wilsonDiff U μ) =
      -((wilsonDiff U ν * wilsonDiff U μ) * charge) := by
    simp only [neg_mul,mul_neg,neg_neg]
    rw [←mul_assoc,hd,mul_assoc,hc,←mul_assoc]
  rw [he,Matrix.neg_apply,mixed_diff_charge_same_site_zero hn U ν μ (Ne.symm hne) i j h,neg_zero]

#print axioms advance_coord_ne
#print axioms diff_coordinate_same_zero
#print axioms diff_other_coordinate_zero
#print axioms mixed_diff_same_site_zero
#print axioms mixed_diff_charge_same_site_zero
#print axioms different_dir_contact_zero
#print axioms mixed_unit_contact_zero
end LatticeGap.FilledWeightFive
end
