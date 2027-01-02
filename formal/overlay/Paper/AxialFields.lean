import Paper.Disjoint

/-! # Chirality of a nonzero correlation at fixed links

The local polynomials in the averaged variables carry definite integer
chirality. A row of the prescribed matrix need not have definite chirality.
The condition on its support below allows this mixing. -/

namespace Paper.Axial
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {k : ℕ}

/-- Sum of the component chiralities in each field, before the Gaussian average. -/
def fieldChirality : Field → ℤ
  | .bilinear u => if u then 2 else -2
  | .strength _ _ s => if s.val < 2 then 1 else -1

private lemma spin_pair (s t : Fin 4) (u : Bool) (x : Lattice N) (a : Fin 3)
    (e : (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) s t ≠ 0) :
    chirality (x,s,a) + chirality (x,t,a) = fieldChirality (.bilinear u) := by
  fin_cases s <;> fin_cases t <;> cases u <;>
    simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
      fieldChirality,chirality] at e ⊢

lemma shifted_rotation (α : ℝ) (x : Lattice N) (U : GaugeField (N*2)) (l : Field) :
    subst (siteRotation α) (shiftedField x U l) =
      Complex.exp (I*α*(fieldChirality l : ℂ)) • shiftedField x U l := by
  have d (p : Component N) : subst (siteRotation α) (gluino p) =
      Complex.exp (I*α*(chirality p : ℂ)) • gluino p := by
    change subst _ (gen p) = _ • gen p
    rw [site_diagonal,subst_diagonal]
  cases l with
  | strength i j s =>
    simp only [shiftedField,latticeField,map_sum,map_smul,d,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  | bilinear u =>
    simp only [shiftedField,plainBilinear,map_sum,map_smul,map_mul,d,smul_mul_smul_comm,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ => ?_
    by_cases z : (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) s t = 0
    · rw [z,zero_smul,zero_smul,smul_zero]
    rw [← Complex.exp_add,← mul_add,← Int.cast_add,spin_pair s t u x a z,smul_comm]

lemma shifted_product (α : ℝ) (x : Fin k → Lattice N) (U : GaugeField (N*2)) (m : Fin k → Field) :
    subst (siteRotation α) (List.ofFn fun j => shiftedField (x j) U (m j)).prod =
      Complex.exp (I*α*((∑ j, fieldChirality (m j) : ℤ) : ℂ)) •
        (List.ofFn fun j => shiftedField (x j) U (m j)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,map_mul,shifted_rotation,
      ih (fun j => x j.succ) (fun j => m j.succ),Fin.sum_univ_succ,
      Int.cast_add,mul_add,Complex.exp_add,smul_mul_smul_comm]

/-- Select a nonvanishing term without commuting any two factors. -/
theorem nonzero_choice (U : GaugeField (N*2)) (x : Fin k → Lattice N) (v : Fin k → Field → ℂ)
    (L : Grassmann N →ₗ[ℂ] ℂ) (h : L (shiftedFields U x v) ≠ 0) :
    ∃ m : Fin k → Field, (∀ j, v j (m j) ≠ 0) ∧
      L (List.ofFn fun j => shiftedField (x j) U (m j)).prod ≠ 0 := by
  induction k generalizing L with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,by simpa [shiftedFields] using h⟩
  | succ k ih =>
    rw [shiftedFields,List.ofFn_succ,List.prod_cons,Finset.sum_mul,map_sum] at h
    obtain ⟨l,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [smul_mul_assoc,map_smul,smul_eq_mul] at p
    obtain ⟨m,a,b⟩ := ih (fun j => x j.succ) (fun j => v j.succ)
      (L ∘ₗ LinearMap.mulLeft ℂ (shiftedField (x 0) U l)) (right_ne_zero_of_mul p)
    refine ⟨Fin.cons l m,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using left_ne_zero_of_mul p
      · simpa only [Fin.cons_succ] using a i
    · simp only [List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]
      exact b

/-- A nonzero target word selects exactly the index of its gauge field.
This holds also when the vacuum coefficient itself vanishes. -/
theorem word_index (cut : Lattice N) (U : GaugeField N) (h : Regular U) (V : GaugeField (N*2))
    (x : Fin k → Lattice N) (inj : Function.Injective x) (v : Fin k → Field → ℂ)
    (ne : berezin (gaussian (onSpin chargeConj * overlap cut U) *
      (List.ofFn fun j => ∑ m, v j m • latticeField (x j) V m).prod) ≠ 0) :
    ∃ m : Fin k → Field, (∀ j, v j (m j) ≠ 0) ∧
      ((∑ j, fieldChirality (m j) : ℤ) : ℂ) = latticeIndex cut U := by
  obtain ⟨c,n,e⟩ := fiber_disjoint (N:=N)
  obtain ⟨m,a,b⟩ := nonzero_choice V x v (fiber cut U)
    (by rw [e cut U V k x inj v]; exact mul_ne_zero n ne)
  refine ⟨m,a,sub_eq_zero.mp ?_⟩
  refine phase_eq (by rw [sub_im,Complex.intCast_im,index_real cut U h,sub_zero]) fun α => ?_
  have r := fiber_rotation cut U h α (List.ofFn fun j => shiftedField (x j) V (m j)).prod
  rw [shifted_product,map_smul,smul_eq_mul] at r
  rw [mul_sub,Complex.exp_sub,mul_right_cancel₀ b r,div_self (Complex.exp_ne_zero _)]

end
end Paper.Axial
