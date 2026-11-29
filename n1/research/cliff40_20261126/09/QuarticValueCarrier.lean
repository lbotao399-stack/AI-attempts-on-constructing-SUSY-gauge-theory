import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite coefficient-norm algebra for a local quartic carrier.  The actual
Haar average, paths, gauge equivariance, and physical support receipts
remain the accompanying analytic obligations.  In particular the tensor
bound is an absolute coefficient sum, not the default Pi norm. -/
namespace QuarticValueCarrier
open scoped BigOperators ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def l1 (a : ι → ℂ) : ℝ := ∑ i, ‖a i‖

theorem l1_nonneg (a : ι → ℂ) : 0 ≤ l1 a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Two monomial factors before ordered exterior collection. -/
theorem monomial_product_sum (a : ι → ℂ) (b : κ → ℂ) :
    (∑ i, ∑ j, ‖a i * b j‖) = l1 a * l1 b := by
  unfold l1
  simp_rw [Complex.norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Four slot factors (the slots need not be distinct physical sites).
This is the tensor bound before signed exterior collection. -/
theorem four_tensor_sum (a b c d : ι → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ‖a i * b j * c k * d l‖) =
      l1 a * l1 b * l1 c * l1 d := by
  have h₂ : (∑ i, ∑ j, ‖a i‖ * ‖b j‖) = l1 a * l1 b := by
    simpa only [Complex.norm_mul] using monomial_product_sum a b
  have h₃ : (∑ i, ∑ j, ∑ k, ‖a i‖ * ‖b j‖ * ‖c k‖) =
      l1 a * l1 b * l1 c := by
    calc
      _ = (∑ i, ∑ j, ‖a i‖ * ‖b j‖) * l1 c := by
        unfold l1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = _ := by rw [h₂]
  calc
    _ = (∑ i, ∑ j, ∑ k, ‖a i‖ * ‖b j‖ * ‖c k‖) * l1 d := by
      unfold l1
      simp_rw [Complex.norm_mul, Finset.sum_mul, Finset.mul_sum]
    _ = _ := by rw [h₃]

theorem four_tensor_bound (a b c d : ι → ℂ) (r : ℝ)
    (hr : 0 ≤ r)
    (ha : l1 a ≤ r) (hb : l1 b ≤ r)
    (hc : l1 c ≤ r) (hd : l1 d ≤ r) :
    (∑ i, ∑ j, ∑ k, ∑ l, ‖a i * b j * c k * d l‖) ≤ r^4 := by
  rw [four_tensor_sum]
  have h1 := mul_le_mul ha hb (l1_nonneg b) hr
  have h2 := mul_le_mul h1 hc (l1_nonneg c) (mul_nonneg hr hr)
  have h3 := mul_le_mul h2 hd (l1_nonneg d) (mul_nonneg (mul_nonneg hr hr) hr)
  calc
    _ ≤ r*r*r*r := h3
    _ = _ := by ring

/-- Four full color substitutions, summed over actual original monomials.
The absolute scalar coefficient is multiplied by the four column sums. -/
theorem four_slots_budget (a : ι → ℂ)
    (K₁ K₂ K₃ K₄ : ι → κ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h₁ : ∀ m, l1 (K₁ m) ≤ r) (h₂ : ∀ m, l1 (K₂ m) ≤ r)
    (h₃ : ∀ m, l1 (K₃ m) ≤ r) (h₄ : ∀ m, l1 (K₄ m) ≤ r) :
    (∑ m, ∑ i, ∑ j, ∑ k, ∑ l,
      ‖a m * (K₁ m i * K₂ m j * K₃ m k * K₄ m l)‖) ≤ r^4 * l1 a := by
  have hm (m : ι) : (∑ i, ∑ j, ∑ k, ∑ l,
      ‖a m * (K₁ m i * K₂ m j * K₃ m k * K₄ m l)‖) ≤ ‖a m‖ * r^4 := by
    calc
      _ = ‖a m‖ * ∑ i, ∑ j, ∑ k, ∑ l,
          ‖K₁ m i * K₂ m j * K₃ m k * K₄ m l‖ := by
        simp_rw [Complex.norm_mul, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (four_tensor_bound (K₁ m) (K₂ m) (K₃ m) (K₄ m) r hr
          (h₁ m) (h₂ m) (h₃ m) (h₄ m)) (norm_nonneg _)
  calc
    _ ≤ ∑ m, ‖a m‖ * r^4 := Finset.sum_le_sum fun m _ => hm m
    _ = _ := by rw [← Finset.sum_mul, mul_comm]; rfl

/-- A unit Euclidean color column in dimension THREE has squared column
l1 sum at most three.  Unitarity/orthogonality supplies the input. -/
theorem three_color_sq (a : Fin 3 → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    l1 a ^2 ≤ 3 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun _ : Fin 3 => 1) (fun i => ‖a i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ha] at h
  exact h

/-- The four-column factor is nine, not three, and two such operations
can conservatively cost eighty-one. -/
theorem sqrt3_four_factor (r : ℝ) (h : r^2 = 3) : r^4 = 9 := by
  calc
    _ = (r^2)^2 := by ring
    _ = _ := by rw [h]; norm_num

/-- Coefficient-sup transport is safely charged by the entrywise bound
3, not sqrt(3), since the maximizing configuration may depend on the
output coefficient. -/
theorem three_color_entrywise (a : Fin 3 → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    l1 a ≤ 3 := by
  calc
    _ ≤ ∑ i : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by norm_num

theorem four_factor_entrywise (a b c d : Fin 3 → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hd : ∀ i, ‖d i‖ ≤ 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, ‖a i * b j * c k * d l‖) ≤ 81 := by
  have h := four_tensor_bound a b c d 3 (by norm_num)
    (three_color_entrywise a ha) (three_color_entrywise b hb)
    (three_color_entrywise c hc) (three_color_entrywise d hd)
  norm_num at h ⊢
  exact h

theorem Haar_then_entrywise_transport (a b c : ℝ)
    (h₁ : b ≤ 9*a) (h₂ : c ≤ 81*b) : c ≤ 729*a := by linarith

theorem four_factor_composition (a b c : ℝ)
    (hac : b ≤ 9*a) (hbc : c ≤ 9*b) : c ≤ 81*a := by linarith

omit [Fintype ι] in
/-- Sorting a tuple of exterior generators into its canonical monomial
groups signed contributions.  A repeated-generator term has weight zero;
a nonrepeated term has weight +1 or -1.  Both are covered by |w|≤1. -/
theorem signed_fiber_collection [DecidableEq κ] (S : Finset ι)
    (a w : ι → ℂ) (g : ι → κ) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) :
    (∑ j, ‖∑ i ∈ S.filter (fun i => g i = j), w i * a i‖) ≤
      ∑ i ∈ S, ‖a i‖ := by
  calc
    _ ≤ ∑ j, ∑ i ∈ S.filter (fun i => g i = j), ‖a i‖ := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ i ∈ S.filter (fun i => g i = j), ‖w i * a i‖ := norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Complex.norm_mul]
          simpa using mul_le_mul_of_nonneg_right
            (hw i (Finset.mem_filter.mp hi).1) (norm_nonneg (a i))
    _ = _ := Finset.sum_fiberwise S g (fun i => ‖a i‖)

/-- Coefficientwise averaging on one positive normalized law does not
increase a uniform l1 price. Finite-average algebra (the integral version
uses the identical triangle inequality at each coefficient). -/
theorem average_l1 (a : κ → ι → ℂ) (p : κ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (C : ℝ) (hC : ∀ j, l1 (a j) ≤ C) :
    l1 (fun i => ∑ j, (p j : ℂ) * a j i) ≤ C := by
  calc
    _ ≤ ∑ i, ∑ j, p j * ‖a j i‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg, hp] using norm_sum_le Finset.univ (fun j => (p j : ℂ) * a j i)
    _ = ∑ j, p j * l1 (a j) := by
      rw [Finset.sum_comm]
      simp_rw [l1, Finset.mul_sum]
    _ ≤ ∑ j, p j * C :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hC j) (hp j)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- An anti-linear signed permutation has the same l1 norm.  In the
physical spin basis B has unit-modulus signed permutation entries. -/
theorem signed_conj_l1 (a s : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, ‖s i‖ = 1) :
    l1 (fun i => s i * conj (a (e i))) = l1 a := by
  unfold l1
  simp_rw [Complex.norm_mul, hs, Complex.norm_conj, one_mul]
  exact e.sum_comp (fun i => ‖a i‖)

/-- Taking the half sum of a coefficient polynomial and its conjugate
signed-permutation reality transform is norm-nonincreasing. -/
theorem reality_symmetrize_l1 (a s : ι → ℂ) (e : ι ≃ ι)
    (hs : ∀ i, ‖s i‖ = 1) :
    l1 (fun i => (1/2 : ℂ) * (a i + s i * conj (a (e i)))) ≤ l1 a := by
  have hh : ‖(1/2 : ℂ)‖ = (1/2:ℝ) := by
    have he : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  calc
    _ ≤ ∑ i, (1/2:ℝ) * (‖a i‖ + ‖s i * conj (a (e i))‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.norm_mul, hh]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      change (1/2:ℝ) * (l1 a + l1 (fun i => s i * conj (a (e i)))) = _
      rw [signed_conj_l1 a s e hs]
      ring

/-- Literal four-slot identity transport of a coefficient array. -/
theorem identity_transport_four [DecidableEq ι] (a : ι → ι → ι → ι → ℂ)
    (p q r s : ι) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      a i j k l * (if i=p then 1 else 0) * (if j=q then 1 else 0) *
        (if k=r then 1 else 0) * (if l=s then 1 else 0)) = a p q r s := by
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

/-- Subtracting the flat reference with actual identity transport has
zero value at the flat reference, coefficient by coefficient. -/
theorem flat_reference_subtract_zero [DecidableEq ι]
    (a : ι → ι → ι → ι → ℂ) (p q r s : ι) :
    a p q r s - (∑ i, ∑ j, ∑ k, ∑ l,
      a i j k l * (if i=p then 1 else 0) * (if j=q then 1 else 0) *
        (if k=r then 1 else 0) * (if l=s then 1 else 0)) = 0 := by
  rw [identity_transport_four, sub_self]

omit [Fintype ι] in
/-- Local-to-rooted enlargement.  A label of grade c pays the old rooted
price p_i and new grade factor f(c).  If its enlarged support hits x then
its old anchor lies in N(c).  The term d(c) bounds the number of those
anchors. The theorem is finite, so no convergence has been assumed. -/
theorem enlarged_root_bound {α : Type*} [DecidableEq α]
    (S : Finset ι) (I : Finset ℕ) (anchor : ι → α)
    (grade : ι → ℕ) (H : ι → Finset α) (x : α)
    (N : ℕ → Finset α) (d f : ℕ → ℝ) (p : ι → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ c, 0 ≤ f c) (hC : 0 ≤ C)
    (hN : ∀ c ∈ I, (N c).card ≤ d c)
    (hH : ∀ i ∈ S, x ∈ H i → grade i ∈ I ∧ anchor i ∈ N (grade i))
    (hroot : ∀ y, ∑ i ∈ S.filter (fun i => anchor i = y), p i ≤ C) :
    (∑ i ∈ S.filter (fun i => x ∈ H i), p i * f (grade i)) ≤
      C * ∑ c ∈ I, d c * f c := by
  classical
  let A := S.filter (fun i => x ∈ H i)
  have hmap : ∀ i ∈ A, grade i ∈ I := by
    intro i hi
    have h := Finset.mem_filter.mp hi
    exact (hH i h.1 h.2).1
  have hgrade (c : ℕ) (hc : c ∈ I) :
      ∑ i ∈ A.filter (fun i => grade i = c), p i ≤ d c * C := by
    let E := A.filter (fun i => grade i = c)
    have hmaps : ∀ i ∈ E, anchor i ∈ N c := by
      intro i hi
      have h₁ := Finset.mem_filter.mp hi
      have h₂ := Finset.mem_filter.mp h₁.1
      simpa [h₁.2] using (hH i h₂.1 h₂.2).2
    change ∑ i ∈ E, p i ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps p]
    calc
      _ ≤ ∑ y ∈ N c, C := by
        apply Finset.sum_le_sum
        intro y _
        calc
          _ ≤ ∑ i ∈ S.filter (fun i => anchor i = y), p i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              have h₁ := Finset.mem_filter.mp hi
              have h₂ := Finset.mem_filter.mp h₁.1
              have h₃ := Finset.mem_filter.mp h₂.1
              exact Finset.mem_filter.mpr ⟨h₃.1,h₁.2⟩
            · intro i _ _
              exact hp i
          _ ≤ _ := hroot y
      _ = (N c).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hN c hc) hC
  change ∑ i ∈ A, p i * f (grade i) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => p i * f (grade i))]
  calc
    _ ≤ ∑ c ∈ I, (d c * C) * f c := by
      apply Finset.sum_le_sum
      intro c hc
      calc
        _ = (∑ i ∈ A.filter (fun i => grade i = c), p i) * f c := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hgrade c hc) (hf c)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring

#print axioms enlarged_root_bound

#print axioms monomial_product_sum
#print axioms four_tensor_sum
#print axioms four_tensor_bound
#print axioms four_slots_budget
#print axioms three_color_sq
#print axioms sqrt3_four_factor
#print axioms three_color_entrywise
#print axioms four_factor_entrywise
#print axioms Haar_then_entrywise_transport
#print axioms four_factor_composition
#print axioms signed_fiber_collection
#print axioms average_l1
#print axioms signed_conj_l1
#print axioms reality_symmetrize_l1
#print axioms identity_transport_four
#print axioms flat_reference_subtract_zero
end QuarticValueCarrier
