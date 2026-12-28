import XuGap.GaugeSitePair
import XuGap.PlusProfiles

/-!
# Gauge changes of actual separated contractions in A and P

No support or index assumption is needed for gauge invariance.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D E : CBlock (FullSlot n)} {f g : BoxSite n → ℝ}

theorem pair_split_exists (n : ℕ) [NeZero n] {k : ℕ} (hk : k ≤ 6) :
    Nonempty ((Fin k ⊕ Fin (6*n^4-k)) ≃ MajoranaPairs n) := by
  apply Fintype.card_eq.mp
  simp only [MajoranaPairs, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    boxSite_count]
  have h := Nat.one_le_pow 4 n (Nat.pos_of_ne_zero (NeZero.ne n))
  omega

theorem plusPair_gauge (hf : plusTests f g) (l : BoxSite n → GaugeSU)
    (hd : Dᵀ * chargeForm n = chargeForm n * D)
    (he : Eᵀ * chargeForm n = chargeForm n * E)
    (hg : (fullGauge l)ᵀ * (chargeForm n * E) * fullGauge l = chargeForm n * D) :
    plusPairValue D f g = plusPairValue E f g := by
  obtain ⟨a⟩ := pair_split_exists n (by decide : 1 ≤ 6)
  obtain ⟨b⟩ := pair_split_exists n (by decide : 2 ≤ 6)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x = y
  · rw [h, hf.apart, zero_mul, zero_mul]
  rw [plusSinglet_gauge x y h l a b hd he hg]

theorem magneticPair_gauge (hf : plusTests f g) (l : BoxSite n → GaugeSU)
    (U : BoxGauge n) :
    plusPairValue (magneticOverlap (gaugeChange l U)) f g =
      plusPairValue (magneticOverlap U) f g :=
  (plusPair_gauge hf l (magneticOverlap_charge U) (magneticOverlap_charge _)
    (magneticMajorana_gauge l U)).symm

theorem physicalPair_gauge (hf : plusTests f g) (l : BoxSite n → GaugeSU)
    (U : BoxGauge n) :
    plusPairValue (physicalOverlap (gaugeChange l U)) f g =
      plusPairValue (physicalOverlap U) f g := by
  have hd (V : BoxGauge n) : (physicalOverlap V)ᵀ * chargeForm n =
      chargeForm n * physicalOverlap V := by
    simpa only [massiveOverlap_zero] using massiveOverlap_charge V 0
  apply (plusPair_gauge hf l (hd U) (hd _) ?_).symm
  simpa only [majoranaMatrix, massiveOverlap_zero] using majoranaMatrix_gauge l U 0

end XuGap

#print axioms XuGap.pair_split_exists
#print axioms XuGap.plusPair_gauge
#print axioms XuGap.magneticPair_gauge
#print axioms XuGap.physicalPair_gauge
