import MassLaw

/-! # Complex mass and the unnormalized Majorana pair source

Continue the polynomial from the real axis using the signed permutation
formula with the same pairing and denominator. Homogeneity then converts
an additive source into the multiplicative mass convention.
-/
namespace Paper.Occupied
open Polynomial Equiv
noncomputable section

private theorem affine_pfaffian_complex {ι n : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Bool ≃ n) (A B : Matrix n n ℂ) :
    ∃ Q : Polynomial ℂ, ∀ z : ℂ, Q.eval z =
      pfaffian e (z • A + (1-z) • B) := by
  let entry := fun i j => X * C (A i j) + (1-X) * C (B i j)
  refine ⟨∑ s : Perm (ι × Bool), C ((Perm.sign s : ℤ) : ℂ) *
    ∏ i, entry (e (s (i,false))) (e (s (i,true))), fun z => ?_⟩
  simp only [pfaffian,eval_finsetSum,eval_mul,eval_C,eval_prod,entry,
    eval_add,eval_X,eval_sub,eval_one,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

private theorem pfaffian_homogeneous {ι n : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι × Bool ≃ n) (z : ℂ) (A : Matrix n n ℂ) :
    pfaffian e (z • A) = z^(Fintype.card ι) * pfaffian e A := by
  simp only [pfaffian,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

/-- The real mass polynomial evaluates to the actual complex Pfaffian ratio. -/
theorem massPoly_eval_complex (z : ℂ) :
    (massPoly cut U).eval₂ (algebraMap ℝ ℂ) z =
      pfaffian (pairs N) (onSpin chargeConj *
        (z • (1 : FieldOp N) + (1-z) • overlap cut U)) /
      pfaffian (pairs N) (onSpin chargeConj) := by
  obtain ⟨Q,hQ⟩ := affine_pfaffian_complex (pairs N) (onSpin chargeConj)
    (onSpin chargeConj * overlap cut U)
  let R := Q * C (pfaffian (pairs N) (onSpin chargeConj))⁻¹
  have hr (w : ℂ) : R.eval w =
      pfaffian (pairs N) (onSpin chargeConj *
        (w • (1 : FieldOp N) + (1-w) • overlap cut U)) /
      pfaffian (pairs N) (onSpin chargeConj) := by
    unfold R
    rw [eval_mul,eval_C,hQ,div_eq_mul_inv,
      mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  have he : (massPoly cut U).map (algebraMap ℝ ℂ) = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨m,rfl⟩
    change ((massPoly cut U).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ m) =
      R.eval (algebraMap ℝ ℂ m)
    have hm : algebraMap ℝ ℂ m • (1 : FieldOp N) +
        (1-algebraMap ℝ ℂ m) • overlap cut U = massive cut U m := by
      rw [show 1-algebraMap ℝ ℂ m = algebraMap ℝ ℂ (1-m) by rw [map_sub,map_one],
        IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,massive]
    rw [eval_map_apply,massPoly_eval,hr,hm]
    change Complex.ofReal ((gluinoIntegral cut U m 0).re) = _
    have hf := Complex.conj_eq_iff_re.mp (gluino_real cut U h m)
    simpa only [gluinoIntegral,add_zero] using hf
  rw [eval₂_eq_eval_map,he,hr]

/-- Additive source at zero physical mass. The change of variable has
a pole at −1. The physical Pfaffian may vanish. -/
theorem gluino_source_complex {z : ℂ} (hz : 1+z ≠ 0) :
    gluinoIntegral cut U 0 (z • onSpin chargeConj) =
      (1+z)^(6*N.val^4) * (massPoly cut U).eval₂ (algebraMap ℝ ℂ) (z/(1+z)) := by
  have hc : Fintype.card (Lattice N × Fin 3 × Bool) = 6*N.val^4 := by
    simp only [Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,ZMod.card]
    ring
  have ha : (1+z) * (z/(1+z)) = z := by field_simp
  have hb : (1+z) * (1-z/(1+z)) = 1 := by rw [mul_sub,mul_one,ha,add_sub_cancel_right]
  have hk : (1+z) • (onSpin chargeConj *
      ((z/(1+z)) • (1 : FieldOp N) + (1-z/(1+z)) • overlap cut U)) =
      onSpin chargeConj * massive cut U 0 + z • onSpin chargeConj := by
    rw [massive,zero_smul,sub_zero,one_smul,zero_add,mul_add,
      mul_smul_comm,mul_smul_comm,mul_one,smul_add,smul_smul,smul_smul,
      ha,hb,one_smul,add_comm]
  rw [gluinoIntegral,← hk,pfaffian_homogeneous,hc,massPoly_eval_complex cut U h,
    mul_div_assoc]

end
end Paper.Occupied
#print axioms Paper.Occupied.massPoly_eval_complex
#print axioms Paper.Occupied.gluino_source_complex
