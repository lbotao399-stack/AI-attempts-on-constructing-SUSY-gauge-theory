import XuGap.RealPolarity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# A Hermitian form for every real bare mass
-/

open XuGap.ActualU1WilsonFrameU01
variable {n : ℕ}

theorem fixed_J : (slotSwap n).fixed (liftSpin spinJ) := by
  intro i j
  let J := slotSwap n
  simp only [slot_entry,(slotSwap n).flip.injective.eq_iff]
  split
  · next h =>
      subst j
      rw [J.opposite, J.real, mul_neg, mul_neg, J.square]
      ring
  · simp

theorem charge_factor : charge (n := n) = - liftSpin spinJ * chir := by
  rw [← liftSpin_neg,chir,liftSpin_mul]
  rfl

variable [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem hermitian_form :
    chir * massive U m =
      (m:ℂ) • chir + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (chir + polarity (wilsonH U))) := by
  simp only [massive,overlap,mul_add,Algebra.mul_smul_comm,mul_one,← mul_assoc,chir_sq,one_mul]

theorem hermitian_mass (ha : gaugeDensity β U ≠ 0) :
    star (chir * massive U m) = chir * massive U m := by
  rw [hermitian_form]
  simp [star_smul,chir_star,polarity_star β U ha,show star (1/2:ℂ) = (1/2:ℂ) by norm_num]

theorem fixed_mass (ha : gaugeDensity β U ≠ 0) :
    (slotSwap n).fixed (chir * massive U m) := by
  let J := slotSwap n
  rw [hermitian_form]
  have c : J.fixed chir := fixed_lift _ real_grading
  exact J.fixed_sum (J.fixed_smul (by simp [map_ofNat]) c)
    (J.fixed_smul (by simp [map_ofNat]) (J.fixed_smul (by simp [map_ofNat]) (J.fixed_sum c (fixed_polarity β U ha))))

theorem majorana_factor :
    majoranaMatrix U m = -liftSpin spinJ * (chir * massive U m) := by
  rw [majoranaMatrix,charge_factor,mul_assoc]

theorem fixed_majorana (ha : gaugeDensity β U ≠ 0) :
    (slotSwap n).fixed (majoranaMatrix U m) := by
  rw [majorana_factor]
  exact (slotSwap n).fixed_prod ((slotSwap n).fixed_neg fixed_J) (fixed_mass β U m ha)

#print axioms XuGap.OriginalMeasure.fixed_J
#print axioms XuGap.OriginalMeasure.charge_factor
#print axioms XuGap.OriginalMeasure.hermitian_form
#print axioms XuGap.OriginalMeasure.hermitian_mass
#print axioms XuGap.OriginalMeasure.fixed_mass
#print axioms XuGap.OriginalMeasure.majorana_factor
#print axioms XuGap.OriginalMeasure.fixed_majorana

end XuGap.OriginalMeasure
