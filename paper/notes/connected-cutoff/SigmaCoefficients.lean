import SigmaMass

/-! # All orders of the massless chiral source, including self contacts -/
namespace Paper.Occupied
open Polynomial MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

/-- Each coefficient uses the same unaveraged field, even at coincident sites. -/
theorem sigma_coeff (U : GaugeField N) (hu : Regular U)
    (j : ℕ) (hj : j ≤ 6*N.val^4) :
    fiber cut U (form (onSpin chargeConj) ^ j) =
      (j.factorial:ℂ) * sigmaConstant N * ((massPoly cut U).coeff j : ℂ) := by
  let F (i : ℕ) := (i.factorial:ℂ)⁻¹ * fiber cut U (form (onSpin chargeConj) ^ i)
  let B := Finset.range (Fintype.card (Component N)+1)
  have hp : ∑ i ∈ B, C (F i) * X^i =
      C (sigmaConstant N) * (massPoly cut U).map (algebraMap ℝ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    refine ((Set.Iio_infinite (1:ℝ)).image hi.injOn).mono ?_
    rintro _ ⟨m,hm,rfl⟩
    change eval (algebraMap ℝ ℂ m) _ = _
    rw [eval_mul,eval_C,eval_map_apply]
    change _ = sigmaConstant N * Complex.ofReal ((massPoly cut U).eval m)
    rw [← sigma_mass cut U hu m hm,eval_finsetSum]
    simp only [gaussianOn,chargeForm_smul,_root_.smul_pow,map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul,eval_pow,eval_C,eval_X]
    change F i * (m:ℂ)^i = _
    unfold F
    ring
  have hcard : Fintype.card (Component N) = 6*N.val^4*2 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    ring
  have hj' : j ∈ B := Finset.mem_range.mpr (by rw [hcard]; omega)
  have h := congrArg (fun P : Polynomial ℂ => P.coeff j) hp
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem j hj',coeff_C_mul_X_pow,if_pos rfl,
    coeff_C_mul,coeff_map] at h
  · change (j.factorial:ℂ)⁻¹ * _ = sigmaConstant N * ((massPoly cut U).coeff j : ℂ) at h
    rw [mul_assoc,← h,mul_inv_cancel_left₀ (by exact_mod_cast (Nat.factorial_ne_zero j))]
  · intro i _ hi
    rw [coeff_C_mul_X_pow,if_neg (Ne.symm hi)]

theorem sigma_coeff_integral {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (j : ℕ) (hj : j ≤ 6*N.val^4) :
    (∫ U, fiber cut (fermionLinks U) (form (onSpin chargeConj) ^ j) ∂μ) =
      (j.factorial:ℂ) * sigmaConstant N * (massCoeff cut μ j : ℂ) := by
  rw [massCoeff,← integral_complex_ofReal,← integral_const_mul]
  exact integral_congr_ae (h.mono fun _ hu => sigma_coeff cut _ hu j hj)

end
end Paper.Occupied
