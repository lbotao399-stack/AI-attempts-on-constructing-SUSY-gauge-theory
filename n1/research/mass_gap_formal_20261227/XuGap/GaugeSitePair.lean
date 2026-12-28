import XuGap.GaugePairRows
import XuGap.SiteSaturation

/-!
# The site singlet including both contact subtractions
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {n : ℕ} [NeZero n] {L P : Type*} [Fintype L] [DecidableEq L]
  [Fintype P] [DecidableEq P]

theorem one_colour_gauge (x : BoxSite n) (g : BoxSite n → GaugeSU)
    (e : (Fin 1 ⊕ P) ≃ MajoranaPairs n) (A : CBlock (FullSlot n)) :
    (∑ a : Fin 3, orderedInsertion e ((fullGauge g)ᵀ * A * fullGauge g)
      (lineRows fun _ => plusLabel x a)) =
      ∑ a : Fin 3, orderedInsertion e A (lineRows fun _ => plusLabel x a) := by
  have h := colour_insertion_gauge (fun _ : Fin 1 => x) g e A
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp
      (fun c => orderedInsertion e A (pairedRows (fun _ => x) c))] at h
  exact h

omit [DecidableEq P] in
theorem two_colour_sum (x y : BoxSite n) (e : (Fin 2 ⊕ P) ≃ MajoranaPairs n)
    (A : CBlock (FullSlot n)) :
    (∑ a : Fin 3, ∑ b : Fin 3, orderedInsertion e A
      (lineRows (chooseLines (plusLabel x a) (plusLabel y b)))) =
      ∑ c : Fin 2 → Fin 3, orderedInsertion e A
        (pairedRows (fun i => if i = 0 then x else y) c) := by
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 3))
  intro c
  unfold pairedRows
  congr 2
  funext i
  fin_cases i <;> rfl

theorem two_colour_gauge (x y : BoxSite n) (g : BoxSite n → GaugeSU)
    (e : (Fin 2 ⊕ P) ≃ MajoranaPairs n) (A : CBlock (FullSlot n)) :
    (∑ a : Fin 3, ∑ b : Fin 3, orderedInsertion e ((fullGauge g)ᵀ * A * fullGauge g)
      (lineRows (chooseLines (plusLabel x a) (plusLabel y b)))) =
    ∑ a : Fin 3, ∑ b : Fin 3, orderedInsertion e A
      (lineRows (chooseLines (plusLabel x a) (plusLabel y b))) := by
  rw [two_colour_sum, two_colour_sum, colour_insertion_gauge]

theorem plusSinglet_gauge (x y : BoxSite n) (hxy : x ≠ y) (g : BoxSite n → GaugeSU)
    (e : (Fin 1 ⊕ L) ≃ MajoranaPairs n) (f : (Fin 2 ⊕ P) ≃ MajoranaPairs n)
    {D E : CBlock (FullSlot n)} (hd : Dᵀ * chargeForm n = chargeForm n * D)
    (he : Eᵀ * chargeForm n = chargeForm n * E)
    (hg : (fullGauge g)ᵀ * (chargeForm n * E) * fullGauge g = chargeForm n * D) :
    sitePairPf D x y = sitePairPf E x y := by
  have hv : chargePf D = chargePf E := by
    rw [chargePf, ← hg, orientedPf_congruence, fullGauge_det, mul_one]
    rfl
  simp only [sitePairPf, centeredPair_rows hd e f (validPlusPair_of_ne hxy _ _),
    centeredPair_rows he e f (validPlusPair_of_ne hxy _ _), Finset.sum_add_distrib, hv, ← hg]
  rw [two_colour_gauge]
  simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, one_colour_gauge]

end XuGap

#print axioms XuGap.one_colour_gauge
#print axioms XuGap.two_colour_sum
#print axioms XuGap.two_colour_gauge
#print axioms XuGap.plusSinglet_gauge
