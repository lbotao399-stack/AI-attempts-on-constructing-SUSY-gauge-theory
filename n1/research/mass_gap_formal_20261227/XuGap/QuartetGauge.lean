import XuGap.QuartetSupport
import XuGap.PairGaugeLaw

/-!
# Gauge invariance of the auxiliary same-site sum

Deleting a repeated line removes two one-line contacts and one
vacuum term. Its ordered four-slot insertion is already zero.
-/

noncomputable section
open Matrix Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {L P : Type*} [Fintype L] [Fintype P]
    {D E : CBlock (FullSlot n)}

theorem orderedInsertion_duplicate [DecidableEq P] (f : (Fin 2 ⊕ P) ≃ MajoranaPairs n)
    (A : CBlock (FullSlot n)) (p : MajoranaPairs n) :
    orderedInsertion f A (lineRows (chooseLines p p)) = 0 := by
  apply sourceTop_repeat _ _ _ (a := (0,0)) (b := (1,0)) (by decide)
  funext i
  simp [lineRows,chooseLines,coordinateRows]
  rfl

variable [DecidableEq L] [DecidableEq P]

theorem distinctMark_self (x : BoxSite n) (a b : Fin 3)
    (hd : Dᵀ * chargeForm n = chargeForm n * D)
    (e : (Fin 1 ⊕ L) ≃ MajoranaPairs n) (f : (Fin 2 ⊕ P) ≃ MajoranaPairs n) :
    distinctMark D (plusLabel x a) (plusLabel x b) =
    let I := fun i => orderedInsertion e (chargeForm n * D) (lineRows (fun _ => plusLabel x i))
    (orderedInsertion f (chargeForm n * D) (lineRows (chooseLines (plusLabel x a) (plusLabel x b))) +
      I a + I b + chargePf D - (if b = a then I a + I a + chargePf D else 0)).re := by
  by_cases ha : b = a
  · subst b
    simp [distinctMark,orderedInsertion_duplicate]
  have hp : validPlusPair (plusLabel x a) (plusLabel x b) := ⟨by simp [plusLabel,Ne.symm ha],rfl,rfl⟩
  simp only [distinctMark,if_neg hp.1,if_neg ha,centeredPair_rows hd e f hp,sub_zero]

theorem twoSiteMark_self_gauge (x : BoxSite n) (g : BoxSite n → GaugeSU)
    (e : (Fin 1 ⊕ L) ≃ MajoranaPairs n) (f : (Fin 2 ⊕ P) ≃ MajoranaPairs n)
    (hd : Dᵀ * chargeForm n = chargeForm n * D)
    (he : Eᵀ * chargeForm n = chargeForm n * E)
    (hg : (fullGauge g)ᵀ * (chargeForm n * E) * fullGauge g = chargeForm n * D) :
    twoSiteMark D x x = twoSiteMark E x x := by
  have hv : chargePf D = chargePf E := by
    rw [chargePf, ← hg, orientedPf_congruence, fullGauge_det, mul_one]
    rfl
  simp only [twoSiteMark, distinctMark_self _ _ _ hd e f, distinctMark_self _ _ _ he e f,
    ← Complex.re_sum, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
    hv, ← hg]
  rw [two_colour_gauge]
  simp only [sum_const, card_univ, ← smul_sum, one_colour_gauge]

theorem twoSiteMark_gauge (x y : BoxSite n) (g : BoxSite n → GaugeSU)
    (hd : Dᵀ * chargeForm n = chargeForm n * D)
    (he : Eᵀ * chargeForm n = chargeForm n * E)
    (hg : (fullGauge g)ᵀ * (chargeForm n * E) * fullGauge g = chargeForm n * D) :
    twoSiteMark D x y = twoSiteMark E x y := by
  obtain ⟨e⟩ := pair_split_exists n (by decide : 1 ≤ 6)
  obtain ⟨f⟩ := pair_split_exists n (by decide : 2 ≤ 6)
  by_cases hxy : x = y
  · subst y
    exact twoSiteMark_self_gauge x g e f hd he hg
  rw [twoSiteMark_apart D hxy, twoSiteMark_apart E hxy, plusSinglet_gauge x y hxy g e f hd he hg]

end XuGap

#print axioms XuGap.orderedInsertion_duplicate
#print axioms XuGap.distinctMark_self
#print axioms XuGap.twoSiteMark_self_gauge
#print axioms XuGap.twoSiteMark_gauge
