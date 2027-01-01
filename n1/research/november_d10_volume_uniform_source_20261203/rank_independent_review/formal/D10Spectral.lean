import D10Rank
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Basic.Complex.BigOperators

/-! Identify the variational inertia with the number of negative eigenvalues
(counted in complex dimension), permitting zero eigenvalues. -/

open scoped BigOperators
noncomputable section
namespace D10Review

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
variable {n : ℕ}

private def restrictCoordinates (b : OrthonormalBasis (Fin n) ℂ V) (p : Fin n → Prop) :
    V →ₗ[ℂ] ({i // p i} → ℂ) :=
  LinearMap.pi fun i => b.toBasis.coord i.val

omit [FiniteDimensional ℂ V] in
private theorem restrictCoordinates_apply (b : OrthonormalBasis (Fin n) ℂ V)
    (p : Fin n → Prop) (x : V) (i : {i // p i}) :
    restrictCoordinates b p x i = b.repr x i.val := by
  exact b.coe_toBasis_repr_apply x i.val

/-- For an arbitrary real diagonal form in orthonormal coordinates, its
variational negative index counts the strictly negative entries of the diagonal. -/
theorem negativeIndex_eq_card_of_diagonal (b : OrthonormalBasis (Fin n) ℂ V)
    (hn : Module.finrank ℂ V = n) (w : Fin n → ℝ) (f : V → ℝ)
    (hf : ∀ x, f x = ∑ i, w i * ‖b.repr x i‖ ^ 2) :
    negativeIndex f = Fintype.card {i // w i < 0} := by
  classical
  let R := restrictCoordinates b fun i => w i < 0
  let S := restrictCoordinates b fun i => ¬ w i < 0
  have hrank : Module.finrank ℂ (LinearMap.range R) ≤ Fintype.card {i // w i < 0} :=
    (LinearMap.range R).finrank_le.trans_eq (Module.finrank_pi ℂ)
  have srank : Module.finrank ℂ (LinearMap.range S) ≤ Fintype.card {i // ¬ w i < 0} :=
    (LinearMap.range S).finrank_le.trans_eq (Module.finrank_pi ℂ)
  have hR {x : V} (hx : x ∈ LinearMap.ker R) (i : Fin n) (h : w i < 0) :
      b.repr x i = 0 := by
    rw [← restrictCoordinates_apply b (fun i => w i < 0) x ⟨i, h⟩]
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i, h⟩
  have hS {x : V} (hx : x ∈ LinearMap.ker S) (i : Fin n) (h : ¬ w i < 0) :
      b.repr x i = 0 := by
    rw [← restrictCoordinates_apply b (fun i => ¬ w i < 0) x ⟨i, h⟩]
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i, h⟩
  apply le_antisymm
  · obtain ⟨W, hW, hd⟩ := exists_negativeIndex_subspace f
    have disj : Disjoint W (LinearMap.ker R) := by
      rw [Submodule.disjoint_def]
      intro x hx hxR
      by_contra hx0
      refine (not_lt_of_ge ?_) (hW x hx hx0)
      rw [hf]
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : w i < 0
      · simp [hR hxR i hi]
      · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
    have hdim := Submodule.finrank_add_finrank_le_of_disjoint disj
    have hrnull := R.finrank_range_add_finrank_ker
    omega
  · have hneg : NegativeOn f (LinearMap.ker S) := by
      intro x hx hx0
      obtain ⟨j, hj⟩ : ∃ i, b.repr x i ≠ 0 := by
        by_contra! h
        exact hx0 (by simpa [h] using (b.sum_repr x).symm)
      have hjw : w j < 0 := by
        by_contra h
        exact hj (hS hx j h)
      rw [hf]
      calc
        _ < ∑ _i : Fin n, (0 : ℝ) := by
          refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, ?_⟩
          · intro i _
            by_cases hi : w i < 0
            · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
            · simp [hS hx i hi]
          · exact mul_neg_of_neg_of_pos hjw (pow_pos (norm_pos_iff.mpr hj) 2)
        _ = 0 := by simp
    have hle := finrank_le_negativeIndex hneg
    have hsnull := S.finrank_range_add_finrank_ker
    have hcompl := Fintype.card_subtype_compl (fun i : Fin n => w i < 0)
    rw [Fintype.card_fin] at hcompl
    have hcnt := Fintype.card_subtype_le (fun i : Fin n => w i < 0)
    rw [Fintype.card_fin] at hcnt
    omega

theorem spectral_quadratic_form (A : V →ₗ[ℂ] V) (hA : A.IsSymmetric)
    (hn : Module.finrank ℂ V = n) (x : V) :
    (@inner ℂ V _ x (A x)).re =
      ∑ i, hA.eigenvalues hn i * ‖(hA.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  classical
  rw [← (hA.eigenvectorBasis hn).repr.inner_map_map x (A x), PiLp.inner_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply, hA.eigenvectorBasis_apply_self_apply hn x i, mul_assoc,
    Complex.mul_conj]
  change ((hA.eigenvalues hn i : ℂ) * (Complex.normSq _ : ℂ)).re = _
  rw [Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Spectral inertia, with each strictly negative eigenvalue counted with its
complex multiplicity. The statement also holds for singular Hermitian operators. -/
theorem inertia_eq_card_negative_eigenvalues (A : V →ₗ[ℂ] V) (hA : A.IsSymmetric)
    (hn : Module.finrank ℂ V = n) :
    inertia A = Fintype.card {i // hA.eigenvalues hn i < 0} :=
  negativeIndex_eq_card_of_diagonal (hA.eigenvectorBasis hn) hn _ _
    (spectral_quadratic_form A hA hn)

theorem inertia_add_inertia_neg_eq_of_injective (A : V →ₗ[ℂ] V) (hA : A.IsSymmetric)
    (h : Function.Injective A) : inertia A + inertia (-A) = Module.finrank ℂ V := by
  classical
  let n := Module.finrank ℂ V
  have hn : Module.finrank ℂ V = n := rfl
  let b := hA.eigenvectorBasis hn
  let w := hA.eigenvalues hn
  have hne (i : Fin n) : w i ≠ 0 := by
    intro hi
    have hev := hA.apply_eigenvectorBasis hn i
    change A (b i) = (w i : ℂ) • b i at hev
    rw [hi] at hev
    have heq : A (b i) = A 0 := by simpa using hev
    exact (b.toBasis.ne_zero i) (h heq)
  have hneg : inertia (-A) = Fintype.card {i // -w i < 0} := by
    apply negativeIndex_eq_card_of_diagonal b hn (fun i => -w i)
    intro x
    simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_mul,
      Finset.sum_neg_distrib]
    exact congrArg Neg.neg (spectral_quadratic_form A hA hn x)
  have hpos (i : Fin n) : -w i < 0 ↔ ¬ w i < 0 := by
    rw [neg_lt_zero]
    exact ⟨fun hp => not_lt_of_ge hp.le, fun hn => lt_of_le_of_ne (le_of_not_gt hn) (hne i).symm⟩
  rw [inertia_eq_card_negative_eigenvalues A hA hn, hneg]
  change Fintype.card {i // w i < 0} + Fintype.card (Subtype fun i => -w i < 0) = n
  have hcard : Fintype.card {i // -w i < 0} = Fintype.card {i // ¬ w i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight hpos)
  rw [hcard, Fintype.card_subtype_compl, Fintype.card_fin]
  have hcnt := Fintype.card_subtype_le (fun i : Fin n => w i < 0)
  rw [Fintype.card_fin] at hcnt
  omega

#print axioms negativeIndex_eq_card_of_diagonal
#print axioms spectral_quadratic_form
#print axioms inertia_eq_card_negative_eigenvalues
#print axioms inertia_add_inertia_neg_eq_of_injective

end D10Review
