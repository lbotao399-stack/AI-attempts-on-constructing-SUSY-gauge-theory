import YM.Hilbert.Kolmogorov

/-!
# OS finite-word quotient and Gram completion interface

Original glue lemmas around the pinned donor `YM.Kernel.host`, not a copied
implementation of its completion. The canonical SYM half-word specialization
is separate. Every statement here quantifies over arbitrary finite word sums;
no distinct-point or distinct-word assumption is made.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace Step19Prep

variable {X : Type} {K : X → X → ℂ}

/-- The exact complex OS pairing, conjugate linear in its first word sum. -/
def pairing (K : X → X → ℂ) (f g : X →₀ ℂ) : ℂ :=
  f.sum fun x a => g.sum fun y b => star a * K x y * b

namespace Completion

variable (S : YM.Kernel.Gram K)
include S

/-- The dense polynomial domain is the image of *all* finite word sums. -/
def domain : Submodule ℂ S.H := LinearMap.range S.stems

/-- The null space is a linear submodule, not a pointwise equivalence guessed
from the labels of words. -/
def nullSpace : Submodule ℂ (X →₀ ℂ) := LinearMap.ker S.stems

/-- The algebraic OS quotient before taking the Hilbert completion. -/
abbrev NullQuotient := (X →₀ ℂ) ⧸ nullSpace S

/-- Exact algebraic identification of the null quotient with the dense domain. -/
def quotientEquivDomain : NullQuotient S ≃ₗ[ℂ] domain S :=
  S.stems.quotKerEquivRange

@[simp] theorem quotientEquivDomain_mk (f : X →₀ ℂ) :
    (quotientEquivDomain S (Submodule.Quotient.mk f) : S.H) = S.stems f := by
  exact LinearMap.quotKerEquivRange_apply_mk S.stems f

/-- Canonical injection of the algebraic null quotient into its completion. -/
def quotientEmbedding : NullQuotient S →ₗ[ℂ] S.H :=
  (domain S).subtype.comp (quotientEquivDomain S).toLinearMap

@[simp] theorem quotientEmbedding_mk (f : X →₀ ℂ) :
    quotientEmbedding S (Submodule.Quotient.mk f) = S.stems f := by
  exact quotientEquivDomain_mk S f

theorem quotientEmbedding_injective : Function.Injective (quotientEmbedding S) := by
  intro x y h
  apply (quotientEquivDomain S).injective
  exact Subtype.ext h

theorem quotientEmbedding_range : Set.range (quotientEmbedding S) = domain S := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact (quotientEquivDomain S q).property
  · intro hx
    refine ⟨(quotientEquivDomain S).symm ⟨x, hx⟩, ?_⟩
    change ((quotientEquivDomain S) ((quotientEquivDomain S).symm ⟨x, hx⟩) : S.H) = x
    simp

/-- The completed Hilbert product restricted to the algebraic OS quotient. -/
def quotientInner (f g : NullQuotient S) : ℂ :=
  inner ℂ (quotientEmbedding S f) (quotientEmbedding S g)

theorem quotientInner_definite (f : NullQuotient S) :
    quotientInner S f f = 0 ↔ f = 0 := by
  unfold quotientInner
  rw [inner_self_eq_zero]
  exact (quotientEmbedding_injective S).eq_iff' (map_zero (quotientEmbedding S))

/-- The Hilbert inner product is the original reflected Gram form, including
all cross terms in arbitrary finite formal combinations. -/
theorem stems_inner (f g : X →₀ ℂ) :
    inner ℂ (S.stems f) (S.stems g) = pairing K f g := by
  classical
  simp only [YM.Kernel.Gram.stems, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right,
    S.measure, pairing, Complex.star_def]
  simp_rw [Finsupp.mul_sum]
  rw [Finsupp.sum_comm]
  apply Finsupp.sum_congr
  intro x hx
  apply Finsupp.sum_congr
  intro y hy
  ring

@[simp] theorem quotientInner_mk (f g : X →₀ ℂ) :
    quotientInner S (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      pairing K f g := by
  simp only [quotientInner, quotientEmbedding_mk, stems_inner]

theorem norm_sq (f : X →₀ ℂ) :
    ‖S.stems f‖ ^ 2 = (pairing K f f).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), stems_inner]
  rfl

/-- Exactly the zero-norm radical is killed. -/
theorem null_iff_pairing_zero (f : X →₀ ℂ) :
    f ∈ nullSpace S ↔ pairing K f f = 0 := by
  change S.stems f = 0 ↔ _
  rw [← stems_inner S]
  exact inner_self_eq_zero.symm

/-- Real quadratic form zero is already sufficient: the Hilbert construction
has not retained vectors of zero seminorm. -/
theorem null_iff_re_pairing_zero (f : X →₀ ℂ) :
    f ∈ nullSpace S ↔ (pairing K f f).re = 0 := by
  change S.stems f = 0 ↔ _
  rw [← norm_sq S]
  simp

/-- A null vector cancels against every finite word sum on the left. -/
theorem null_pairing_left {f : X →₀ ℂ} (hf : pairing K f f = 0)
    (g : X →₀ ℂ) : pairing K f g = 0 := by
  have h : S.stems f = 0 := (null_iff_pairing_zero S f).mpr hf
  rw [← stems_inner S, h, inner_zero_left]

/-- A null vector cancels against every finite word sum on the right. -/
theorem null_pairing_right {f : X →₀ ℂ} (hf : pairing K f f = 0)
    (g : X →₀ ℂ) : pairing K g f = 0 := by
  have h : S.stems f = 0 := (null_iff_pairing_zero S f).mpr hf
  rw [← stems_inner S, h, inner_zero_right]

/-- Equality in the completed Hilbert space has exactly the OS null relation. -/
theorem stems_eq_iff (f g : X →₀ ℂ) :
    S.stems f = S.stems g ↔ pairing K (f - g) (f - g) = 0 := by
  rw [← null_iff_pairing_zero S]
  change _ ↔ S.stems (f - g) = 0
  rw [map_sub, sub_eq_zero]

/-- Pairing is unchanged by replacing either representative by a null-equivalent
one. This is well-definedness of the descended quotient pairing. -/
theorem pairing_respects_quotient (f f' g g' : X →₀ ℂ)
    (hf : pairing K (f - f') (f - f') = 0)
    (hg : pairing K (g - g') (g - g') = 0) :
    pairing K f g = pairing K f' g' := by
  rw [← stems_inner S, ← stems_inner S, (stems_eq_iff S f f').mpr hf,
    (stems_eq_iff S g g').mpr hg]

theorem domain_dense : Dense (domain S : Set S.H) := S.whole

theorem quotientEmbedding_dense : DenseRange (quotientEmbedding S) := by
  rw [DenseRange, quotientEmbedding_range]
  exact domain_dense S

theorem word_mem_domain (x : X) : S.plant x ∈ domain S := by
  exact ⟨Finsupp.single x 1, S.one x⟩

/-- Every dense-domain vector has a finite-word representative. -/
theorem domain_representative (v : domain S) :
    ∃ f : X →₀ ℂ, S.stems f = (v : S.H) := v.property

/-- An arbitrary list, including repetitions, has the exact finite Gram matrix. -/
theorem finite_list_inner {m n : ℕ} (x : Fin m → X) (y : Fin n → X)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    inner ℂ (∑ i, a i • S.plant (x i)) (∑ j, b j • S.plant (y j)) =
      ∑ i, ∑ j, star (a i) * K (x i) (y j) * b j := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, S.measure,
    Complex.star_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A relation annihilating every original word is killed by the OS quotient.
This is the interface for multilinearity/source relations of the hierarchy. -/
theorem relation_of_word_pairings (f : X →₀ ℂ)
    (h : ∀ y, f.sum (fun x a => star a * K x y) = 0) : S.stems f = 0 := by
  apply (null_iff_pairing_zero S f).mpr
  unfold pairing
  rw [Finsupp.sum_comm]
  simp_rw [← Finsupp.sum_mul, h, zero_mul]
  simp

/-- A zero source word does not survive as a spurious basis vector. -/
theorem plant_zero_of_row (x : X) (h : ∀ y, K x y = 0) : S.plant x = 0 := by
  have hz := relation_of_word_pairings S (Finsupp.single x 1) (by
    intro y
    simp [h])
  simpa using hz

/-- Source additivity is inherited by the OS vectors when verified on the
original Gram rows. There is no separate free-word linearity axiom. -/
theorem plant_add_of_rows (x y z : X)
    (h : ∀ w, K z w = K x w + K y w) : S.plant z = S.plant x + S.plant y := by
  have hz := relation_of_word_pairings S
    (Finsupp.single z 1 - (Finsupp.single x 1 + Finsupp.single y 1)) (by
      intro w
      rw [Finsupp.sum_sub_index (by intros; simp [sub_mul])]
      rw [Finsupp.sum_add_index' (by intro; simp) (by intros; simp [add_mul])]
      simp [h])
  simpa only [map_sub, map_add, S.one, sub_eq_zero] using hz

/-- Complex source linearity descends with the conjugation in the first Gram
slot explicitly accounted for. -/
theorem plant_smul_of_rows (x z : X) (c : ℂ)
    (h : ∀ w, K z w = star c * K x w) : S.plant z = c • S.plant x := by
  have hz := relation_of_word_pairings S
    (Finsupp.single z 1 - Finsupp.single x c) (by
      intro w
      rw [Finsupp.sum_sub_index (by intros; simp [sub_mul])]
      simp [h])
  simpa only [map_sub, S.one, YM.Kernel.Gram.stems,
    Finsupp.linearCombination_single, one_smul, sub_eq_zero] using hz

/-- Explicit finite-list form of zero-norm identification. Coefficients and
labels may repeat and the length can be zero. -/
theorem finite_list_null_iff {m : ℕ} (x : Fin m → X) (a : Fin m → ℂ) :
    (∑ i, a i • S.plant (x i)) = 0 ↔
      (∑ i, ∑ j, star (a i) * K (x i) (x j) * a j) = 0 := by
  rw [← finite_list_inner S x x a a]
  exact inner_self_eq_zero.symm

/-- No null cross terms survive between arbitrary finite word lists. -/
theorem finite_list_null_cancels {m n : ℕ} (x : Fin m → X) (y : Fin n → X)
    (a : Fin m → ℂ) (b : Fin n → ℂ)
    (h : (∑ i, ∑ j, star (a i) * K (x i) (x j) * a j) = 0) :
    (∑ i, ∑ j, star (a i) * K (x i) (y j) * b j) = 0 := by
  rw [← finite_list_inner S x y a b, (finite_list_null_iff S x a).mpr h,
    inner_zero_left]

/-- A normalized empty word is a unit vacuum in this same space. -/
def vacuum (empty : X) : S.H := S.plant empty

@[simp] theorem vacuum_inner (empty : X) (hnorm : K empty empty = 1) :
    inner ℂ (vacuum S empty) (vacuum S empty) = 1 := by
  exact (S.measure empty empty).trans hnorm

@[simp] theorem vacuum_norm (empty : X) (hnorm : K empty empty = 1) :
    ‖vacuum S empty‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), vacuum_inner S empty hnorm]
  norm_num

theorem vacuum_ne_zero (empty : X) (hnorm : K empty empty = 1) :
    vacuum S empty ≠ 0 := by
  intro h
  have := vacuum_norm S empty hnorm
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem vacuum_mem_domain (empty : X) : vacuum S empty ∈ domain S :=
  word_mem_domain S empty

/-- Vacuum-to-word expectations have exactly their original normalization. -/
theorem vacuum_word (empty x : X) :
    inner ℂ (vacuum S empty) (S.plant x) = K empty x := S.measure empty x

end Completion

/-- Choose the donor's separated Hilbert completion, whose inputs are precisely
positivity of the supplied kernel. No additional analytic existence is asserted. -/
def reconstructed (hK : YM.Analysis.NNKernel K) : YM.Kernel.Gram K :=
  Classical.choice (YM.Kernel.host hK)

/-- A normalized positive kernel has a nonzero normalized vacuum, exact Gram
pairing, dense domain, and null cancellation in one and the same completion. -/
theorem normalized_reconstruction (hK : YM.Analysis.NNKernel K)
    (empty : X) (hnorm : K empty empty = 1) :
    ∃ S : YM.Kernel.Gram K,
      ‖Completion.vacuum S empty‖ = 1 ∧
      Dense (Completion.domain S : Set S.H) ∧
      (∀ f g, inner ℂ (S.stems f) (S.stems g) = pairing K f g) ∧
      (∀ f g, pairing K f f = 0 → pairing K f g = 0) := by
  let S := reconstructed hK
  exact ⟨S, Completion.vacuum_norm S empty hnorm, Completion.domain_dense S,
    Completion.stems_inner S, fun f g h => Completion.null_pairing_left S h g⟩

#print axioms Completion.stems_inner
#print axioms Completion.null_iff_pairing_zero
#print axioms Completion.null_pairing_left
#print axioms Completion.pairing_respects_quotient
#print axioms Completion.quotientEquivDomain
#print axioms Completion.quotientInner_definite
#print axioms Completion.quotientEmbedding_dense
#print axioms Completion.relation_of_word_pairings
#print axioms Completion.finite_list_null_cancels
#print axioms normalized_reconstruction

end Step19Prep
