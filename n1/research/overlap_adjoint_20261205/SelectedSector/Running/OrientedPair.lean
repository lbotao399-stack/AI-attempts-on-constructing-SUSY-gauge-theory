import Mathlib

/-! Stationary §§2,4. A word w records the two directed planes
(w 0,w 1) and (w 2,w 3). At a single matter anchor consider the
ordinary moment after extracting the common color metric. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open Equiv

def properMoment (M : (Fin 4 → Fin 4) → ℝ) : Prop :=
  ∀ (p : Perm (Fin 4)) (s : Fin 4 → ℤˣ), (∏ i, s i) = Perm.sign p →
    ∀ w : Fin 4 → Fin 4, M (p ∘ w) = ((∏ i, s (w i) : ℤˣ) : ℤ) * M w

def axisFlip (r t : Fin 4) : ℤˣ := if t = r then -1 else 1

def reflectedMoment (M : (Fin 4 → Fin 4) → ℝ) : Prop :=
  ∀ (r : Fin 4) (w : Fin 4 → Fin 4), M w = ((∏ i, axisFlip r (w i) : ℤˣ) : ℤ) * M w

theorem flip_product (r : Fin 4) : (∏ t, axisFlip r t) = -1 := by
  simp [axisFlip]

def volumePair (w : Fin 4 → Fin 4) : ℝ :=
  if h : Function.Bijective w then ((Perm.sign (Equiv.ofBijective w h) : ℤ) : ℝ) else 0

theorem volumePair.perm (p : Perm (Fin 4)) :
    volumePair p = ((Perm.sign p : ℤ) : ℝ) := by
  rw [volumePair,dif_pos p.bijective]
  rfl

theorem volumePair.proper : properMoment volumePair := by
  intro p s hs w
  by_cases h : Function.Bijective w
  · let q := Equiv.ofBijective w h
    change volumePair ⇑(p * q) = ((∏ i, s (q i) : ℤˣ) : ℤ) * volumePair q
    rw [volumePair.perm,volumePair.perm,Perm.sign_mul,Equiv.prod_comp q s,hs,Units.val_mul,
      Int.cast_mul]
  · rw [volumePair,volumePair,dif_neg h,dif_neg (mt (Equiv.comp_bijective w p).mp h),mul_zero]

theorem volumePair.reorder (p : Perm (Fin 4)) (w : Fin 4 → Fin 4) :
    volumePair (w ∘ p) = ((Perm.sign p : ℤ) : ℝ) * volumePair w := by
  by_cases h : Function.Bijective w
  · let q := Equiv.ofBijective w h
    change volumePair ⇑(q * p) = _ * volumePair q
    rw [volumePair.perm,volumePair.perm,Perm.sign_mul,Units.val_mul,Int.cast_mul,mul_comm]
  · rw [volumePair,volumePair,dif_neg h,dif_neg (mt (Equiv.bijective_comp p w).mp h),mul_zero]

theorem volumePair.exchange (w : Fin 4 → Fin 4) (i j : Fin 4) (h : i ≠ j) :
    volumePair (w ∘ Equiv.swap i j) = -volumePair w := by
  rw [volumePair.reorder,Perm.sign_swap h]
  simp

theorem volumePair.normal : volumePair id = 1 := by
  change volumePair (Equiv.refl (Fin 4)) = 1
  rw [volumePair.perm,Perm.sign_refl]
  norm_num

theorem volumePair.reversal : ¬ reflectedMoment volumePair := by
  intro h
  have he := h 0 id
  simp only [id_eq,volumePair.normal,flip_product] at he
  norm_num at he

#print axioms XuGap.SelectedSector.properMoment
#print axioms XuGap.SelectedSector.axisFlip
#print axioms XuGap.SelectedSector.reflectedMoment
#print axioms XuGap.SelectedSector.flip_product
#print axioms XuGap.SelectedSector.volumePair
#print axioms XuGap.SelectedSector.volumePair.perm
#print axioms XuGap.SelectedSector.volumePair.proper
#print axioms XuGap.SelectedSector.volumePair.reorder
#print axioms XuGap.SelectedSector.volumePair.exchange
#print axioms XuGap.SelectedSector.volumePair.normal
#print axioms XuGap.SelectedSector.volumePair.reversal
end XuGap.SelectedSector
