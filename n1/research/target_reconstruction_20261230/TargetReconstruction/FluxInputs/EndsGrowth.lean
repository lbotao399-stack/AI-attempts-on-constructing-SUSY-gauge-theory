import TargetReconstruction.FluxInputs.EndsCut

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

abbrev sem (s : Finset (ℕ × ℕ)) := s.sup (schwartzSeminormFamily ℂ Space ℂ)

/-- Finite suprema of Schwartz seminorms are continuous. -/
theorem sem_cont (s : Finset (ℕ × ℕ)) : Continuous (sem s : Test → ℝ) :=
  Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm i

/-- The diagonal contraction rescales only the spatial coordinates. -/
def shrink (R : ℕ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2
    (Matrix.diagonal fun i : Fin 4 => if i = 3 then 1 else (rad R)⁻¹))

/-- The factors of the diagonal map are between the reciprocal radius and one. -/
theorem shrink_norm (R : ℕ) (x : Space) :
    ‖shrink R x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ rad R * ‖shrink R x‖ := by
  let d := fun i : Fin 4 => if i = 3 then 1 else (rad R)⁻¹
  have e (i : Fin 4) : shrink R x i = d i * x i := Matrix.mulVec_diagonal d x.ofLp i
  have h := rad_one R
  have hp := rad_pos R
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e,norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_of_le_one_left (norm_nonneg _)
    simp only [d]
    split
    · simp
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ h
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e,norm_mul,← mul_pow,← mul_assoc]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply le_mul_of_one_le_left (norm_nonneg _)
    simp only [d]
    split
    · simpa using h
    rw [Real.norm_of_nonneg (by positivity),mul_inv_cancel₀ hp.ne']

/-- Each weighted seminorm grows at most like the corresponding power of the radius. -/
theorem growth_one {h : ℕ → Test} (hh : IsChargeSequence h) (R r n : ℕ) :
    SchwartzMap.seminorm ℂ r n (h R) ≤ rad R ^ r * SchwartzMap.seminorm ℂ r n (h 0) := by
  have eq : (h R : Space → ℂ) = (h 0) ∘ (shrink R) := by
    obtain ⟨t,b,_,_,_,_,e⟩ := hh
    funext x
    let d := fun i : Fin 4 => if i = 3 then 1 else (rad R)⁻¹
    have L (i : Fin 4) : shrink R x i = d i * x i := Matrix.mulVec_diagonal d x.ofLp i
    have hi (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    simp [e,L,d,hi,rad,div_eq_inv_mul]
  have op : ‖shrink R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => by rw [one_mul]; exact (shrink_norm R x).1
  have hr := rad_pos R
  refine SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (by positivity) (apply_nonneg _ _)) fun x => ?_
  have le : ‖iteratedFDeriv ℝ n (h R) x‖ ≤ ‖iteratedFDeriv ℝ n (h 0) (shrink R x)‖ := by
    rw [eq, (shrink R).iteratedFDeriv_comp_right ((h 0).smooth n) x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) op)
  calc
    _ ≤ (rad R * ‖shrink R x‖)^r * ‖iteratedFDeriv ℝ n (h 0) (shrink R x)‖ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (shrink_norm R x).2 r) le (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ _ _ _ _) (by positivity)

omit [AddCommGroup V] [Module ℂ V] in
/-- The regularity bound makes a current on a fixed vector polynomially bounded. -/
theorem growth (reg : Regular T) (J : V) {h : ℕ → Test} (hh : IsChargeSequence h)
    (ψ : T.domain) : ∃ (p : ℕ) (B : ℝ), ∀ R, ‖T.field J (h R) ψ‖ ≤ B * rad R ^ p := by
  obtain ⟨E,_,hb,_⟩ := reg.bounds
  obtain ⟨N,hN⟩ := hb J
  obtain ⟨C,s,hs⟩ := hN 0
  let p := s.sup Prod.fst
  refine ⟨p, |C| * sem s (h 0) * ‖(E^N) ψ‖, fun R => ?_⟩
  have b : sem s (h R) ≤ rad R ^ p * sem s (h 0) := by
    have hr := rad_pos R
    refine Seminorm.finset_sup_apply_le (mul_nonneg (by positivity) (apply_nonneg _ _)) ?_
    rintro ⟨r,n⟩ hi
    exact (growth_one hh R r n).trans (mul_le_mul
      (pow_le_pow_right₀ (rad_one R) (Finset.le_sup (f := Prod.fst) hi))
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ Space ℂ) (x := h 0) hi) (apply_nonneg _ _) (by positivity))
  have bound : ‖T.field J (h R) ψ‖ ≤ C * sem s (h R) * ‖(E^N) ψ‖ := by
    simpa [sem] using hs (h R) ψ
  refine bound.trans ?_
  have B := mul_le_mul (le_abs_self C) b (apply_nonneg _ _) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right B (norm_nonneg _)).trans_eq (by ring)

end
end TargetReconstruction.Flux.Ends
