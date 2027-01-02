import SigmaCoefficients

/-! # Ordinary physical moments of the complete charge form

An additive source t for the physical field rescales the original mass to
t/(1+t). Keeping the determinant of the scalar change of variables gives
all contact terms, including the top degree and singular backgrounds. -/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open Matrix Polynomial
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
include h

theorem physical_charge_source (t : ℝ) (ht : 0 < t) :
    berezinOn (gaussianOn (onSpin chargeConj * overlap cut U +
      (t:ℂ) • onSpin chargeConj)) =
      (1+(t:ℂ))^(6*N.val^4) * (Complex.ofReal ((massPoly cut U).eval (t/(1+t))) *
        massIntegral N) := by
  let M := onSpin chargeConj * massive cut U (t/(1+t))
  let c : ℂ := Real.sqrt (1+t)
  have hc : c^2 = 1+(t:ℂ) := by
    rw [show c = (Real.sqrt (1+t) : ℂ) from rfl,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have he : (c • (1:FieldOp N))ᵀ * M * (c • 1) =
      onSpin chargeConj * overlap cut U + (t:ℂ) • onSpin chargeConj := by
    rw [transpose_smul,transpose_one,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      smul_smul,←sq,hc,← Complex.ofReal_one,← Complex.ofReal_add,Complex.coe_smul,
      Complex.coe_smul]
    unfold M massive
    rw [mul_add,mul_smul_comm,mul_one,mul_smul_comm,smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ (by positivity : (1+t:ℝ) ≠ 0),mul_sub,mul_one,
      mul_div_cancel₀ _ (by positivity : (1+t:ℝ) ≠ 0),add_sub_cancel_right,one_smul,add_comm]
  have hn : Fintype.card (Component N) = 2*(6*N.val^4) := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    ring
  rw [← he,← gaussian_subst,berezin_subst,det_smul,det_one,mul_one,hn,pow_mul,hc,
    massPoly_eval,Complex.conj_eq_iff_re.mp (gluino_real cut U h _),← gluino_berezin cut U h]
  rfl

theorem physical_charge_moment (j : ℕ) (hj : j ≤ 6*N.val^4) :
    berezin (gaussian (onSpin chargeConj * overlap cut U) *
      form (onSpin chargeConj) ^ j) =
      (j.factorial:ℂ) * massIntegral N *
        ∑ i ∈ Finset.range (j+1),
          ((massPoly cut U).coeff i:ℂ) * ((6*N.val^4-i).choose (j-i):ℂ) := by
  let n := 6*N.val^4
  let A := onSpin chargeConj * overlap cut U
  let H := onSpin (N:=N) chargeConj
  let F := fun r : ℕ => (r.factorial:ℂ)⁻¹ * berezinOn (gaussianOn A * form H ^ r)
  let G := fun r : ℕ => C ((massPoly cut U).coeff r:ℂ) * (1+X)^(n-r) * X^r
  let B := Finset.range (Fintype.card (Component N)+1)
  have hp : ∑ r ∈ B, C (F r) * X^r =
      C (massIntegral N) * ∑ r ∈ Finset.range (n+1), G r := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    refine ((Set.Ioi_infinite (0:ℝ)).image hi.injOn).mono ?_
    rintro _ ⟨t,ht,rfl⟩
    change eval (t:ℂ) _ = _
    have hl : eval (t:ℂ) (∑ r ∈ B, C (F r) * X^r) =
        berezinOn (gaussianOn (A + (t:ℂ) • H)) := by
      rw [eval_finsetSum,ConnectedCutoff.gaussian_add]
      conv => rhs; rw [show gaussianOn ((t:ℂ) • H) =
        ∑ r ∈ B, (r.factorial:ℂ)⁻¹ • form ((t:ℂ) • H)^r from rfl]
      rw [Finset.mul_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul,eval_C,eval_pow,eval_X,chargeForm_smul,_root_.smul_pow,mul_smul_comm,
        mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      unfold F
      ring
    rw [hl,physical_charge_source cut U h t ht,eval_mul,eval_C,eval_finsetSum,
      eval_eq_sum_range' (Nat.lt_succ_of_le (mass_degree cut U h (massPoly_eval cut U))),
      Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hz : 1+(t:ℂ) ≠ 0 := by
      exact_mod_cast (show (1+t:ℝ) ≠ 0 from by have : 0 < t := ht; positivity)
    simp only [G,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
    change (1+(t:ℂ))^n * _ = massIntegral N * (((massPoly cut U).coeff i:ℂ) * (1+(t:ℂ))^(n-i) * (t:ℂ)^i)
    rw [pow_sub₀ _ hz hi',div_pow]
    ring
  have hcard : Fintype.card (Component N) = 6*N.val^4*2 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    ring
  have hj' : j ∈ B := Finset.mem_range.mpr (by rw [hcard]; omega)
  have eq := congrArg (fun P : Polynomial ℂ => P.coeff j) hp
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem j hj',coeff_C_mul_X_pow,if_pos rfl,
    coeff_C_mul,finsetSum_coeff] at eq
  · have hr : ∑ i ∈ Finset.range (n+1), (G i).coeff j =
        ∑ i ∈ Finset.range (j+1),
          ((massPoly cut U).coeff i:ℂ) * ((n-i).choose (j-i):ℂ) := by
      have hjn : j ≤ n := hj
      rw [← Finset.sum_subset (f := fun i => (G i).coeff j)
        (Finset.range_mono (Nat.succ_le_succ hjn)) (by
          intro i _ hi
          rw [Finset.mem_range] at hi
          unfold G
          rw [coeff_mul_X_pow',if_neg (by omega)])]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      unfold G
      rw [coeff_mul_X_pow',if_pos (by omega),coeff_C_mul,coeff_one_add_X_pow]
    rw [hr] at eq
    change _ = _ * _ at eq
    rw [mul_assoc,← eq]
    exact (mul_inv_cancel_left₀ (by exact_mod_cast (Nat.factorial_ne_zero j) :
      (j.factorial:ℂ) ≠ 0) (berezinOn (gaussianOn A * form H ^ j))).symm
  · intro i _ hi
    rw [coeff_C_mul_X_pow,if_neg (Ne.symm hi)]

end
end Paper.Occupied
