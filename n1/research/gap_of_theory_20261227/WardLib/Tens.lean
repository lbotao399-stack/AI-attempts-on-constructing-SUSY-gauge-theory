import Mathlib
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology

/-! Tensor powers of `(1, w, η)`. Every polynomial in `(w, η)` of degree at most `D` is a linear functional of
`ten D (pt w η)`, and every complex matrix acts on them, with the adjoint matrix as adjoint. Used by T10. -/
namespace GoT.WardLib.Tens

abbrev Idx := Option (Fin 4 ⊕ Fin 4)
abbrev E (D : ℕ) := EuclideanSpace ℂ (Fin D → Idx)

/-- `(1, w, η)` -/
def pt (w η : Fin 4 → ℂ) : Idx → ℂ
  | none => 1
  | some a => Sum.elim w η a

def ten (D : ℕ) (x : Idx → ℂ) : E D := (WithLp.equiv 2 _).symm fun i => ∏ j, x (i j)
theorem ten_apply (D x i) : ten D x i = ∏ j, x (i j) := rfl

/-- the matrix `1 ⊕ H ⊕ H` -/
def big (H : Matrix (Fin 4) (Fin 4) ℂ) : Matrix Idx Idx ℂ
  | none, none => 1
  | some (.inl a), some (.inl b) => H a b
  | some (.inr a), some (.inr b) => H a b
  | _, _ => 0

theorem big_pt (H w η) : big H *ᵥ pt w η = pt (H *ᵥ w) (H *ᵥ η) := by
  ext i
  rcases i with _ | a | a <;> simp [big, pt, Matrix.mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sum_type]

theorem big_star (H) : (big H)ᴴ = big Hᴴ := by
  ext i j
  rcases i with _ | a | a <;> rcases j with _ | b | b <;> simp [big, Matrix.conjTranspose_apply]

def mat (D : ℕ) (H : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin D → Idx) (Fin D → Idx) ℂ :=
  fun i i' => ∏ j, big H (i j) (i' j)

def act (D : ℕ) (H : Matrix (Fin 4) (Fin 4) ℂ) : E D →ₗ[ℂ] E D := Matrix.toEuclideanLin (mat D H)

theorem act_apply (D H) (x : E D) (i) : act D H x i = ∑ i', mat D H i i' * x i' := rfl

theorem act_ten (D H w η) : act D H (ten D (pt w η)) = ten D (pt (H *ᵥ w) (H *ᵥ η)) := by
  ext i
  rw [act_apply, ten_apply, ← big_pt]
  simp only [mat, ten_apply, ← Finset.prod_mul_distrib, Matrix.mulVec, dotProduct]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem act_adj (D H) : LinearMap.adjoint (act D H) = act D Hᴴ := by
  rw [act, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, act]
  congr 1
  ext i j
  simp only [mat, Matrix.conjTranspose_apply, star_prod, ← big_star]

/-- transpose of the derivative along `η` -/
def dMat (D : ℕ) : Matrix (Fin D → Idx) (Fin D → Idx) ℂ := fun i i' =>
  if ∃ j b, i j = some (.inr b) then 0 else
    ∑ j, match i j with
      | some (.inl a) => if i' = Function.update i j (some (.inr a)) then 1 else 0
      | _ => 0

def dL (D : ℕ) : E D →ₗ[ℂ] E D := Matrix.toEuclideanLin (dMat D)
theorem dL_apply (D) (x : E D) (i) : dL D x i = ∑ i', dMat D i i' * x i' := rfl

theorem deriv_euc {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℂ ι} {f' : EuclideanSpace ℂ ι} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) t) : HasDerivAt f f' t := by
  have a := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr h)
  exact a

theorem dL_ten (D : ℕ) (c : ℝ → Fin 4 → ℂ) (c' : Fin 4 → ℂ) (t : ℝ) (h : ∀ a, HasDerivAt (fun t => c t a) (c' a) t) :
    HasDerivAt (fun t => ten D (pt (c t) 0)) (dL D (ten D (pt (c t) c'))) t := by
  refine deriv_euc fun i => ?_
  rw [dL_apply]
  simp only [ten_apply, dMat]
  by_cases e : ∃ j b, i j = some (.inr b)
  · obtain ⟨j, b, hj⟩ := e
    have z (t) : ∏ k, pt (c t) 0 (i k) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, pt])
    have q : ∃ j b, i j = some (.inr b) := ⟨j, b, hj⟩
    simp only [z, if_pos q, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  · simp only [if_neg e]
    let u : Fin D → ℂ := fun j => match i j with
      | some (.inl a) => c' a
      | _ => 0
    have h1 (j) : HasDerivAt (fun t => pt (c t) 0 (i j)) (u j) t := by
      rcases r : i j with _ | a | a
      · simp only [u, r, pt]; exact hasDerivAt_const _ _
      · simp only [u, r, pt, Sum.elim_inl]; exact h a
      · exact absurd ⟨j, a, r⟩ e
    have h2 := HasDerivAt.finset_prod (u := Finset.univ) fun j _ => h1 j
    refine h2.congr_deriv ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases r : i j with _ | a | a
    · simp [u, r]
    · simp only [u, r, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rcases r' : i k with _ | b | b
      · rfl
      · rfl
      · exact absurd ⟨k, b, r'⟩ e
    · exact absurd ⟨j, a, r⟩ e

theorem dL_eq (D : ℕ) (w η : Fin 4 → ℂ) :
    HasDerivAt (fun t : ℝ => ten D (pt (w + (t : ℂ) • η) 0)) (dL D (ten D (pt w η))) 0 := by
  have := dL_ten D (fun t => w + (t : ℂ) • η) η 0 fun a => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (η a)).const_add (w a)
  simpa using this

theorem act_dL (D : ℕ) (H w η) : act D H (dL D (ten D (pt w η))) = dL D (act D H (ten D (pt w η))) := by
  rw [act_ten]
  have a := ((act D H).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (dL_eq D w η)
  refine a.unique ?_
  have b := dL_eq D (H *ᵥ w) (H *ᵥ η)
  refine b.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change act D H (ten D _) = _
  rw [act_ten, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero]

/-- Polynomials are functionals of the tensors. -/
theorem poly (p : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) : ∃ D₀, ∀ D ≥ D₀, ∃ ℓ : E D →ₗ[ℂ] ℂ,
    ∀ w η, ℓ (ten D (pt w η)) = p.eval (Sum.elim w η) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun D _ => ⟨a • LinearMap.proj fun _ => none, fun w η => by
      change a * ten D (pt w η) _ = _
      simp [ten_apply, pt]⟩⟩
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨max A B, fun D hD => ?_⟩
    obtain ⟨l, hl⟩ := hA D ((le_max_left _ _).trans hD)
    obtain ⟨m, hm⟩ := hB D ((le_max_right _ _).trans hD)
    exact ⟨l + m, fun w η => by simp [hl, hm]⟩
  | mul_X p n hp =>
    obtain ⟨A, hA⟩ := hp
    refine ⟨A + 1, fun D hD => ?_⟩
    obtain ⟨D, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    obtain ⟨l, hl⟩ := hA D (by omega)
    let r : E (D + 1) →ₗ[ℂ] E D :=
      { toFun := fun x => (WithLp.equiv 2 _).symm fun i => x (Fin.cons (some n) i)
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    refine ⟨l.comp r, fun w η => ?_⟩
    have : r (ten (D + 1) (pt w η)) = (Sum.elim w η n) • ten D (pt w η) := by
      ext i
      change ∏ j, pt w η ((Fin.cons (some n) i : Fin (D+1) → Idx) j) = _ * ∏ j, pt w η (i j)
      rw [Fin.prod_univ_succ]
      simp [pt]
    rw [LinearMap.comp_apply, this, map_smul, hl]
    simp [mul_comm]

theorem act_mul_ten (D H K w η) : act D H (act D K (ten D (pt w η))) = act D (H * K) (ten D (pt w η)) := by
  simp only [act_ten, Matrix.mulVec_mulVec]

theorem cont_ten (D : ℕ) : Continuous fun x : (Fin 4 → ℂ) × (Fin 4 → ℂ) => ten D (pt x.1 x.2) := by
  refine (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => continuous_finset_prod _ fun j _ => ?_)
  rcases i j with _ | a | a <;> simp only [pt, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

end GoT.WardLib.Tens
