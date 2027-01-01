import Su2Thermal.Orientation

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/SpinReality.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Equiv
variable {n : Shape}

def slotSwap (n : Shape) : SpinSwap (Slot n) where
  flip := prodCongr (Equiv.refl _) (prodCongr spinSwap.flip (Equiv.refl _))
  coeff i := spinSwap.coeff i.2.1
  twice i := by
    change (i.1,spinSwap.flip (spinSwap.flip i.2.1),i.2.2) = _
    rw [spinSwap.twice]
  opposite i := spinSwap.opposite _
  square i := spinSwap.square _
  real i := spinSwap.real _

theorem slot_entry (i j : Slot n) :
    liftSpin spinJ i j = if (slotSwap n).flip i = j then (slotSwap n).coeff i else 0 := by
  simp only [liftSpin,spin_entry,slotSwap,prodCongr_apply,Prod.map,Equiv.refl_apply,
    Prod.ext_iff]
  split_ifs <;> first | rfl | tauto

theorem left_J (M : Op n) (i j : Slot n) :
    (liftSpin (n := n) spinJ * M) i j = (slotSwap n).coeff i * M ((slotSwap n).flip i) j := by
  rw [Matrix.mul_apply]
  simp [slot_entry,ite_mul]

theorem fixed_lift (M : Matrix (Fin 4) (Fin 4) ℂ) (h : spinSwap.fixed M) :
    (slotSwap n).fixed (liftSpin M) := by
  intro i j
  simp only [liftSpin,slotSwap,prodCongr_apply,Prod.map,Equiv.refl_apply]
  split
  · exact h _ _
  simp

theorem fixed_shift (U : Config n) (μ : Fin 4) :
    (slotSwap n).fixed (shift U μ) := by
  intro i j
  simp only [shift,slotSwap,prodCongr_apply,Prod.map,Equiv.refl_apply,
    spinSwap.flip.injective.eq_iff]
  split
  · next h =>
      by_cases e : (coord i.1 μ).val + 1 = axis n μ <;> simp [h.2,spinSwap.square,spinSeam,e]
  · simp

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/RealPolarity.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Thermal.ActualU1WilsonFrameU01 Thermal.ActualU1AdmittedPolarityU01
open Thermal.ActualU1PolaritySpectralU01

theorem chir_star {n : Shape} : star (chir (n := n)) = chir := by
  unfold chir
  rw [liftSpin_star, grading_star]

theorem chir_sq {n : Shape} : chir (n := n) * chir = 1 := by
  unfold chir
  rw [liftSpin_mul, grading_sq, liftSpin_one]

variable {n : Shape} (β : ℝ) (U : Config n)

theorem fixed_wilson : (slotSwap n).fixed (wilsonH U) := by
  let J := slotSwap n
  refine J.fixed_prod (fixed_lift _ real_grading) ?_
  refine J.fixed_sum (J.fixed_neg J.fixed_one) (J.fixed_finset _ _ ?_)
  intro μ
  have h := fixed_shift U μ
  have c : conj (1/2:ℂ) = 1/2 := by simp [map_ofNat]
  exact J.fixed_sum (J.fixed_sub J.fixed_one (J.fixed_smul c (J.fixed_sum h (J.fixed_star h))))
    (J.fixed_prod (fixed_lift _ (real_gamma μ)) (J.fixed_smul c (J.fixed_sub h (J.fixed_star h))))

theorem fixed_polarity (ha : gaugeDensity β U ≠ 0) :
    (slotSwap n).fixed (polarity (wilsonH U)) := by
  let J := slotSwap n
  have h := fixed_wilson U
  refine J.fixed_prod (J.fixed_smul (by simp [map_ofNat]) h)
    (J.fixed_series _ (actual_series_summable β U ha) ?_)
  intro k
  exact J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow
    (J.fixed_sub J.fixed_one (J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow h 2))) k)

theorem polarity_star (ha : gaugeDensity β U ≠ 0) :
    star (polarity (wilsonH U)) = polarity (wilsonH U) := by
  rw [actual_polarity_is_spectral_sign β U ha]
  unfold spec
  rw [star_mul,star_mul,star_star,Matrix.star_eq_conjTranspose (Matrix.diagonal _),
    Matrix.diagonal_conjTranspose]
  have h (d : Slot n → ℝ) : star (fun i => (d i:ℂ)) = fun i => (d i:ℂ) := by
    funext i
    simp
  rw [h,mul_assoc]

theorem polarity_sq (ha : gaugeDensity β U ≠ 0) :
    polarity (wilsonH U) * polarity (wilsonH U) = 1 := by
  let V := (actual_wilson_hermitian U).eigenvectorUnitary
  let d := fun i => if 0 < (actual_wilson_hermitian U).eigenvalues i then (1:ℝ) else -1
  have hd : d*d = 1 := by ext i; simp [d]; split <;> simp
  rw [actual_polarity_is_spectral_sign β U ha, spec_mul V.val V.property.1 d d, hd,
    spec_one V.val V.property.2]

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/HermitianMass.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Thermal.ActualU1WilsonFrameU01
variable {n : Shape}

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

variable (β : ℝ) (U : Config n) (m : ℝ)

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

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/OrderedReality.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
variable {n : Shape}

theorem skew_form (T : Op n) (hs : star T = T) (hf : (slotSwap n).fixed T)
    (i j : Slot n) :
    (-liftSpin (n := n) spinJ * T) j i = -(-liftSpin (n := n) spinJ * T) i j := by
  let J := slotSwap n
  have t : T (J.flip j) i = conj (T i (J.flip j)) := by
    exact (congrArg (fun M : Op n => M (J.flip j) i) hs).symm
  rw [neg_mul,Matrix.neg_apply,Matrix.neg_apply,left_J,left_J,t,hf,J.opposite,J.twice]
  change -(J.coeff j * (J.coeff i * -J.coeff j * T (J.flip i) j)) = - -(J.coeff i * T (J.flip i) j)
  calc
    _ = J.coeff j * J.coeff j * (J.coeff i * T (J.flip i) j) := by ring
    _ = _ := by rw [J.square,one_mul,neg_neg]

def orderedFlip (n : Shape) : SlotPerm (slotCount n) :=
  ((slotOrder n).symm.trans (slotSwap n).flip).trans (slotOrder n)

def orderedSign (n : Shape) : Row (slotCount n) :=
  fun i => (slotSwap n).coeff ((slotOrder n).symm i)

theorem ordered_reality (M : Op n) (h : (slotSwap n).fixed M) :
    SpinReality (orderedMatrix M) (orderedFlip n) (orderedSign n) := by
  intro i j
  simp only [orderedMatrix,orderedSign,orderedFlip,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  exact h _ _

attribute [local instance] slot_nonzero
variable (β : ℝ) (U : Config n) (m : ℝ)

theorem skew_majorana (ha : gaugeDensity β U ≠ 0) :
    Skew (orderedMatrix (majoranaMatrix U m)) := by
  rw [majorana_factor]
  intro i j
  exact skew_form _ (hermitian_mass β U m ha) (fixed_mass β U m ha) _ _

theorem vacuum_real (e : Even n.space) (ha : gaugeDensity β U ≠ 0) :
    conj (vacuum U m) = vacuum U m := by
  obtain ⟨r,hr⟩ := slot_even n
  exact calibrated_real _ _ _ (show 2*r = slotCount n by omega)
    (ordered_reality _ (fixed_majorana β U m ha)) _
    (ordered_reality _ (fixed_majorana β U 1 ha)) (unit_mass_vacuum e U)

end Thermal.OriginalMeasure
end
end
