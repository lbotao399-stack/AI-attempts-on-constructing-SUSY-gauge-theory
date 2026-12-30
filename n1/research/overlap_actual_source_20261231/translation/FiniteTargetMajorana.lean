import FiniteSignedBerezin

/-! The actual signed unitary shift of Paper's Wilson and overlap operators.
The CFC step uses the finite real spectrum of the *literal* hermitianWilson
matrix, including possible zero eigenvalues (isolated in the finite spectrum).
It neither replaces Real.sign by a polynomial nor assumes invertibility. -/
set_option autoImplicit false
noncomputable section
open Paper Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace Step17Prep.Finite
attribute [local instance] YM.CF.opCStarAlgebra
variable {N : ℕ+}

private theorem signedRows_mul (cut : Paper.Lattice N) (μ : Fin 4)
    (A : FieldOp N) (p q : Component N) :
    (signedRows cut μ * A) p q = seam cut p.1 μ * A (componentTranslation (unitStep μ) p) q := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (componentTranslation (unitStep μ) p)]
  · rw [signedRows_apply, if_pos rfl]
  · intro j hj hn
    rw [signedRows_apply, if_neg (Ne.symm hn), zero_mul]
  · simp

private theorem mul_signedRows_star (cut : Paper.Lattice N) (μ : Fin 4)
    (A : FieldOp N) (p q : Component N) :
    (A * star (signedRows cut μ)) p q = A p (componentTranslation (unitStep μ) q) * seam cut q.1 μ := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (componentTranslation (unitStep μ) q)]
  · rw [Matrix.star_apply, signedRows_apply, if_pos rfl, seam_star]
  · intro j hj hn
    rw [Matrix.star_apply, signedRows_apply, if_neg (Ne.symm hn), star_zero, mul_zero]
  · simp

/-- The actual signed component permutation is unitary. -/
theorem signedRows_unitary (cut : Paper.Lattice N) (μ : Fin 4) :
    signedRows cut μ ∈ unitaryGroup (Component N) ℂ := by
  classical
  rw [mem_unitaryGroup_iff]
  ext p q
  rw [mul_signedRows_star, signedRows_apply]
  by_cases h : p = q
  · subst q
    rw [if_pos rfl, seam_sq, Matrix.one_apply_eq]
  · rw [if_neg ((componentTranslation (unitStep μ)).injective.ne h), zero_mul, Matrix.one_apply_ne h]

def signedUnitary (cut : Paper.Lattice N) (μ : Fin 4) : YM.CF.UNI (Component N) :=
  ⟨signedRows cut μ, signedRows_unitary cut μ⟩

abbrev shiftConj (cut : Paper.Lattice N) (μ : Fin 4) := YM.CF.twist (signedUnitary cut μ)

/-- Conjugation formula with its two explicit site signs. -/
theorem shiftConj_entry (cut : Paper.Lattice N) (μ : Fin 4) (A : FieldOp N) (p q : Component N) :
    shiftConj cut μ A p q = seam cut p.1 μ * seam cut q.1 μ *
      A (componentTranslation (unitStep μ) p) (componentTranslation (unitStep μ) q) := by
  rw [YM.CF.twist_formula]
  change (signedRows cut μ * A * star (signedRows cut μ)) p q = _
  rw [mul_signedRows_star, signedRows_mul]
  ring

/-- Covariance of the actual hop yields covariance after signed conjugation. -/
theorem shiftConj_hopping (cut : Paper.Lattice N) (μ i : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (hopping cut U i) = hopping cut (translateGauge (unitStep μ) U) i := by
  ext p q
  rw [shiftConj_entry, hopping_unit_covariant]
  calc
    _ = (seam cut p.1 μ * seam cut p.1 μ) * (seam cut q.1 μ * seam cut q.1 μ) *
      hopping cut (translateGauge (unitStep μ) U) i p q := by ring
    _ = _ := by rw [seam_sq, seam_sq, one_mul, one_mul]

/-- All gamma and charge matrices keep their original spin and colour entries. -/
theorem shiftConj_spin (cut : Paper.Lattice N) (μ : Fin 4) (B : Matrix (Fin 4) (Fin 4) ℂ) :
    shiftConj cut μ (onSpin B) = onSpin B := by
  ext p q
  rw [shiftConj_entry]
  change seam cut p.1 μ * seam cut q.1 μ * (if p.1+unitStep μ=q.1+unitStep μ then B p.2.1 q.2.1 *
    (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2.2 q.2.2 else 0) =
    (if p.1=q.1 then B p.2.1 q.2.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2.2 q.2.2 else 0)
  by_cases h : p.1=q.1
  · simp only [h, if_true, seam_sq, one_mul]
  · have hn : p.1+unitStep μ ≠ q.1+unitStep μ := fun hh => h (add_right_cancel hh)
    simp [h, hn]

theorem shiftConj_wilson (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (wilson cut U) = wilson cut (translateGauge (unitStep μ) U) := by
  simp only [wilson, map_add, map_sub, map_neg, map_one, map_sum, map_smul, map_star, map_mul,
    shiftConj_hopping, shiftConj_spin]

theorem shiftConj_hermitianWilson (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (hermitianWilson cut U) = hermitianWilson cut (translateGauge (unitStep μ) U) := by
  simp only [hermitianWilson, map_mul, shiftConj_wilson, shiftConj_spin]

private theorem hermitianWilson_selfAdjoint (cut : Paper.Lattice N) (U : GaugeField N) :
    IsSelfAdjoint (hermitianWilson cut U) := by
  rw [← Paper.hermitian_is]
  exact (YM.CF.Lat.frame adjointHom U cut).selfadjoint

set_option maxHeartbeats 1800000 in
/-- The exact finite CFC sign commutes with the signed unitary. It is continuous
on the finite spectrum, not on all ℝ. No spectral gap assumption is used. -/
theorem shiftConj_sign (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (cfc Real.sign (hermitianWilson cut U)) =
      cfc Real.sign (shiftConj cut μ (hermitianWilson cut U)) := by
  have ha := hermitianWilson_selfAdjoint cut U
  have hcont : Continuous (shiftConj cut μ) := by
    have h : ⇑(shiftConj cut μ) = fun A : FieldOp N => signedRows cut μ * A * star (signedRows cut μ) := by
      funext A; exact YM.CF.twist_formula _ _
    rw [h]
    fun_prop
  exact StarAlgHomClass.map_cfc (R := ℝ) (S := ℝ) (A := FieldOp N) (B := FieldOp N)
    (p := IsSelfAdjoint) (q := IsSelfAdjoint) (shiftConj cut μ) Real.sign (hermitianWilson cut U)
    ((hermitianWilson cut U).finite_real_spectrum.continuousOn _) hcont ha (ha.map (shiftConj cut μ))

/-- Literal Paper.overlap with its CFC sign and original 1/2 normalization. -/
theorem shiftConj_overlap (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (overlap cut U) = overlap cut (translateGauge (unitStep μ) U) := by
  simp only [overlap, map_smul, map_add, map_mul, map_one, shiftConj_spin, shiftConj_sign,
    shiftConj_hermitianWilson]

/-- Actual Majorana matrix covariance before any integral. -/
theorem shiftConj_majorana (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    shiftConj cut μ (onSpin chargeConj * overlap cut U) =
      onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U) := by
  rw [map_mul, shiftConj_spin, shiftConj_overlap]

theorem majorana_slot (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N)
    (p q : Component N) :
    (onSpin chargeConj * overlap cut U : FieldOp N) (componentTranslation (unitStep μ) p)
      (componentTranslation (unitStep μ) q) = seam cut p.1 μ * seam cut q.1 μ *
      (onSpin chargeConj * overlap cut (translateGauge (unitStep μ) U) : FieldOp N) p q := by
  rw [← shiftConj_majorana, shiftConj_entry]
  symm
  calc
    _ = (seam cut p.1 μ * seam cut p.1 μ) * (seam cut q.1 μ * seam cut q.1 μ) *
      (onSpin chargeConj * overlap cut U : FieldOp N) (componentTranslation (unitStep μ) p)
        (componentTranslation (unitStep μ) q) := by ring
    _ = _ := by rw [seam_sq, seam_sq, one_mul, one_mul]

#print axioms signedRows_unitary
#print axioms shiftConj_entry
#print axioms shiftConj_hopping
#print axioms shiftConj_spin
#print axioms shiftConj_wilson
#print axioms shiftConj_hermitianWilson
#print axioms shiftConj_sign
#print axioms shiftConj_overlap
#print axioms majorana_slot
end Step17Prep.Finite
