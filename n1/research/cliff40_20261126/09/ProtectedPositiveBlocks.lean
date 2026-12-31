import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite reductions of the protected positive block theorem. Physical
Haar, actual word support and shell geometry, conditional source and
connected gas binding are established analytically in the accompanying note. -/
namespace ProtectedPositiveBlocks
open scoped BigOperators

/-- Each touched block has its own protection packet of distinct raw
cover centers. Summing their different sizes is the correct packing. -/
theorem variable_center_packing {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (I : Finset ι) (C : Finset σ) (P : ι → Finset σ) (N : ι → ℕ)
    (hP : ∀ i ∈ I, P i ⊆ C) (hN : ∀ i ∈ I, N i ≤ (P i).card)
    (hd : (I : Set ι).PairwiseDisjoint P) :
    ∑ i ∈ I, N i ≤ C.card := by
  calc
    _ ≤ ∑ i ∈ I, (P i).card := Finset.sum_le_sum hN
    _ = (I.biUnion P).card := (Finset.card_biUnion hd).symm
    _ ≤ C.card := Finset.card_le_card (Finset.biUnion_subset.mpr hP)

/-- Pay complete block-cover enlargement with a distinct raw-word
packing reserve, not a native endpoint distance interchange. -/
theorem raw_cover_reserve {ι : Type*} (I : Finset ι) (w κ c k : ℝ)
    (N a : ι → ℝ) (hκ : 0 ≤ κ) (hpack : ∑ i ∈ I, N i ≤ k) :
    Real.exp (w*(c+∑ i ∈ I, a i)) ≤
      Real.exp (w*c+κ*k)*∏ i ∈ I, Real.exp (w*a i-κ*N i) := by
  rw [← Real.exp_sum,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  nlinarith [mul_nonneg hκ (sub_nonneg.mpr hpack)]

/-- All touched normalized-block support invoices retain their small
factors. For multi-hit words, there are at least two. -/
theorem block_invoice_product {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (h1 : ε ≤ 1) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hb : ∀ i ∈ I, a i ≤ ε) (hcard : 2 ≤ I.card) :
    ∏ i ∈ I, a i ≤ ε^2 := by
  calc
    _ ≤ ∏ _i ∈ I, ε := Finset.prod_le_prod₀ ha hb
    _ = ε^I.card := Finset.prod_const ε
    _ ≤ ε^2 := pow_le_pow_of_le_one hε h1 hcard

/-- Root in an added block halo: pay all possible original intersection
sites, with its own invoice including the reciprocal halo size. -/
theorem added_root_invoice (v H d ε : ℝ) (n : ℕ)
    (_hv : 0 ≤ v) (hH : 0 ≤ H) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (h : (1+v)*d ≤ ε) :
    v*H*d*ε^n ≤ H*ε^(n+1) := by
  have h0 : v*d ≤ ε := by nlinarith
  calc
    _ = H*(v*d)*ε^n := by ring
    _ ≤ H*ε*ε^n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 hH) (pow_nonneg hε _)
    _ = _ := by rw [pow_succ]; ring

/-- Independent positively normalized block densities retain every
actual block normalizer, with no signed species division. -/
theorem product_normalization {ι : Type*} (I : Finset ι) (f z : ι → ℝ) :
    ∏ i ∈ I, f i/z i = (∏ i ∈ I, f i)/(∏ i ∈ I, z i) := by
  rw [Finset.prod_div_distrib]

/-- Fixed global address masks depend only on the active intersection,
not an unrelated choice of held/active block outside its footprint. -/
theorem active_mask_compatible {ι : Type*} [DecidableEq ι]
    (I I' J : Finset ι) (v : ℝ) (h : I∩J = I'∩J) :
    (if (I∩J).Nonempty then v else 0) = (if (I'∩J).Nonempty then v else 0) := by rw [h]

/-- Arbitrarily large pointed atoms need no lower partition estimate:
each nilpotent proof mark is priced separately, then extracted. -/
theorem marker_budget {ι : Type*} (I : Finset ι) (b : ι → ℝ) (η : ℝ)
    (hI : I.Nonempty) (hb : ∀ i ∈ I, 0 < b i) :
    ∑ i ∈ I, (η/((I.card:ℝ)*b i))*b i = η := by
  have hn : (0:ℝ) < I.card := by exact_mod_cast hI.card_pos
  calc
    _ = ∑ _i ∈ I, η/(I.card:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [ne_of_gt (hb i hi), ne_of_gt hn]
    _ = (I.card:ℝ)*(η/(I.card:ℝ)) := by simp [nsmul_eq_mul]
    _ = η := by field_simp [ne_of_gt hn]

/-- Optional scalar interpolation stays positive pointwise. -/
theorem positive_scalar_interpolation (t x : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 < (1-t)+t*Real.exp x := by
  by_cases ht : t=0
  · simp [ht]
  have hp := mul_pos (lt_of_le_of_ne h0 (Ne.symm ht)) (Real.exp_pos x)
  linarith

#print axioms variable_center_packing
#print axioms raw_cover_reserve
#print axioms block_invoice_product
#print axioms added_root_invoice
#print axioms product_normalization
#print axioms active_mask_compatible
#print axioms marker_budget
#print axioms positive_scalar_interpolation
end ProtectedPositiveBlocks
