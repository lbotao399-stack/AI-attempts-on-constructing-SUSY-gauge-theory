import SelectedSector.OrderedContact

/-! An AP hop never contributes to an on-site contraction. This also
covers the two-site period and the seam. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

theorem hop_ne (hn : 2 ≤ n) (x : Site n) (μ : Fin 4) : x ≠ advance x μ := by
  have e : coord (advance x μ) μ = coord x μ + 1 := by
    fin_cases μ <;> simp [coord,advance]
  intro h
  rw [← h] at e
  have he : (1 : Fin n) = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  have hp := congrArg Fin.val he
  rw [Fin.val_one',Nat.mod_eq_of_lt hn,Fin.val_zero] at hp
  contradiction

theorem difference_local (hn : 2 ≤ n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1 = j.1) : wilsonDiff U μ i j = 0 := by
  have f : shift U μ i j = 0 := if_neg fun k => hop_ne hn i.1 μ (h.trans k.1)
  have b : shift U μ j i = 0 := if_neg fun k => hop_ne hn j.1 μ (h.symm.trans k.1)
  simp [wilsonDiff,Matrix.star_apply,f,b]

theorem contact_derivative_left (hn : 2 ≤ n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1 = j.1) :
    contacts n (LatticeGap.row (wilsonDiff U μ i) * FreeAlgebra.ι ℂ j) = 0 := by
  rw [LatticeGap.row,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [smul_mul_assoc,map_smul,contacts_two]
  by_cases e : k.1 = j.1
  · rw [difference_local hn U μ i k (h.trans e.symm),zero_smul]
  · simp [charge,liftSpin,e]

theorem contact_derivative_right (hn : 2 ≤ n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1 = j.1) :
    contacts n (FreeAlgebra.ι ℂ i * LatticeGap.row (wilsonDiff U μ j)) = 0 := by
  rw [LatticeGap.row,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [mul_smul_comm,map_smul,contacts_two]
  by_cases e : i.1 = k.1
  · rw [difference_local hn U μ j k (h.symm.trans e),zero_smul]
  · simp [charge,liftSpin,e]

#print axioms XuGap.SelectedSector.hop_ne
#print axioms XuGap.SelectedSector.difference_local
#print axioms XuGap.SelectedSector.contact_derivative_left
#print axioms XuGap.SelectedSector.contact_derivative_right
end XuGap.SelectedSector
