import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite algebra for distinguishable Ward insertions.  The parity
relations below are hypotheses on the actual exterior/even-squarefree
algebra: odd marks anticommute with odd payloads and even marks commute.
The mathematical proof separately identifies the physical inserted
observables and its chart/Haar receipts. -/
namespace WardMarks
open scoped BigOperators

def crossBit (p q : Bool) : ℕ := if p && q then 1 else 0

def phase (R : Type*) [Ring R] (p q : Bool) : R := (-1)^crossBit p q

theorem signPow_comm {R : Type*} [Ring R] (n : ℕ) (x : R) :
    Commute ((-1:R)^n) x := (Commute.neg_one_left x).pow_left n

theorem phase_sq {R : Type*} [Ring R] (p q : Bool) :
    phase R p q * phase R p q = 1 := by
  cases p <;> cases q <;> simp [phase, crossBit]

/-- External marker of the same parity as its physical observable:
moving the second marker to the left carries the graded sign. -/
theorem paired_two_normal {R : Type*} [Ring R] (a b x y : R) (p q : Bool)
    (h : x*b = phase R p q * (b*x)) :
    (a*x)*(b*y) = phase R p q * ((a*b)*(x*y)) := by
  unfold phase at *
  calc
    _ = a*(x*b)*y := by noncomm_ring
    _ = a*((-1:R)^crossBit p q * (b*x))*y := by rw [h]
    _ = (a*((-1:R)^crossBit p q))*(b*x)*y := by noncomm_ring
    _ = _ := by rw [← (signPow_comm (crossBit p q) a).eq]; noncomm_ring

/-- Each paired mark is squarefree even though an odd mark may
anticommute with its own odd payload. -/
theorem paired_square_zero {R : Type*} [Ring R] (a x : R) (p : Bool)
    (ha : a*a = 0) (h : x*a = phase R p p * (a*x)) :
    (a*x)*(a*x) = 0 := by
  rw [paired_two_normal a a x x p p h, ha, zero_mul, mul_zero]

/-- Two total-even pairs commute in the actual superalgebra. No false
assumption that all individual payloads commute is used. -/
theorem even_pairs_commute {R : Type*} [Ring R] (a b x y : R) (p q : Bool)
    (hab : a*b = phase R p q * (b*a))
    (hxy : x*y = phase R p q * (y*x))
    (hxb : x*b = phase R p q * (b*x))
    (hya : y*a = phase R p q * (a*y)) :
    (a*x)*(b*y) = (b*y)*(a*x) := by
  have hnormal := paired_two_normal a b x y p q hxb
  have hnormal' := paired_two_normal b a y x p q hya
  rw [hnormal, hnormal', hab, hxy]
  cases p <;> cases q <;> simp [phase, crossBit]

structure PairMark (R : Type*) where
  odd : Bool
  marker : R
  value : R

def crossingCount {R : Type*} (p : Bool) : List (PairMark R) → ℕ
  | [] => 0
  | a::L => crossBit p a.odd + crossingCount p L

/-- Number of crossings needed when all external marker variables are
pulled to the left, preserving the given relative order. -/
def pairCrossCount {R : Type*} : List (PairMark R) → ℕ
  | [] => 0
  | a::L => pairCrossCount L + crossingCount a.odd L

def markerProd {R : Type*} [Ring R] (L : List (PairMark R)) : R :=
  (L.map PairMark.marker).prod

def valueProd {R : Type*} [Ring R] (L : List (PairMark R)) : R :=
  (L.map PairMark.value).prod

def pairedProd {R : Type*} [Ring R] (L : List (PairMark R)) : R :=
  (L.map (fun a => a.marker*a.value)).prod

/-- Push one payload past an ordered list of external variables. -/
theorem payload_through_markers {R : Type*} [Ring R]
    (p : Bool) (x : R) (L : List (PairMark R))
    (h : ∀ a ∈ L, x*a.marker = phase R p a.odd*(a.marker*x)) :
    x*markerProd L = (-1:R)^crossingCount p L * (markerProd L*x) := by
  induction L with
  | nil => simp [markerProd, crossingCount]
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    let A := (-1:R)^crossBit p a.odd
    let B := (-1:R)^crossingCount p L
    have hA : x*a.marker = A*(a.marker*x) := ha
    have hB : x*markerProd L = B*(markerProd L*x) := ht
    have hc : a.marker*B = B*a.marker := ((signPow_comm (crossingCount p L) a.marker).eq).symm
    change x*(a.marker*markerProd L) =
      (-1:R)^(crossBit p a.odd + crossingCount p L)*((a.marker*markerProd L)*x)
    calc
      _ = (x*a.marker)*markerProd L := by noncomm_ring
      _ = A*(a.marker*(x*markerProd L)) := by rw [hA]; noncomm_ring
      _ = A*(a.marker*(B*(markerProd L*x))) := by rw [hB]
      _ = A*((a.marker*B)*(markerProd L*x)) := by noncomm_ring
      _ = _ := by rw [hc, pow_add]; change _ = (A*B)*_; noncomm_ring

/-- For any ordered selected list of distinguishable marks, the exact
coefficient sign is minus once for every crossing of two odd labels.
This formula keeps the *original ordered* payload product. -/
theorem ordered_mark_normal_form {R : Type*} [Ring R] (L : List (PairMark R))
    (h : ∀ a ∈ L, ∀ b ∈ L,
      a.value*b.marker = phase R a.odd b.odd*(b.marker*a.value)) :
    pairedProd L = (-1:R)^pairCrossCount L * (markerProd L*valueProd L) := by
  induction L with
  | nil => simp [pairedProd, markerProd, valueProd, pairCrossCount]
  | cons a L ih =>
    have hrest := ih (fun b hb c hc => h b (by simp [hb]) c (by simp [hc]))
    have hx := payload_through_markers a.odd a.value L
      (fun b hb => h a (by simp) b (by simp [hb]))
    let A := (-1:R)^pairCrossCount L
    let B := (-1:R)^crossingCount a.odd L
    have hA : pairedProd L = A*(markerProd L*valueProd L) := hrest
    have hB : a.value*markerProd L = B*(markerProd L*a.value) := hx
    have hca : (a.marker*a.value)*A = A*(a.marker*a.value) :=
      ((signPow_comm (pairCrossCount L) (a.marker*a.value)).eq).symm
    have hcb : a.marker*B = B*a.marker :=
      ((signPow_comm (crossingCount a.odd L) a.marker).eq).symm
    change (a.marker*a.value)*pairedProd L =
      (-1:R)^(pairCrossCount L+crossingCount a.odd L)*
        ((a.marker*markerProd L)*(a.value*valueProd L))
    calc
      _ = ((a.marker*a.value)*A)*(markerProd L*valueProd L) := by rw [hA]; noncomm_ring
      _ = A*(a.marker*(a.value*markerProd L)*valueProd L) := by rw [hca]; noncomm_ring
      _ = A*(a.marker*(B*(markerProd L*a.value))*valueProd L) := by rw [hB]
      _ = A*((a.marker*B)*(markerProd L*a.value)*valueProd L) := by noncomm_ring
      _ = _ := by rw [hcb, pow_add]; change _ = (A*B)*_; noncomm_ring

/-- External labels remain distinct even when they have identical
physical arguments. Finset here is the label-address set, not a set
of values. This distributive identity is in the total-even subalgebra. -/
theorem exact_subset_expansion {ι R : Type*} [CommSemiring R]
    (S : Finset ι) (m : ι → R) :
    (∏ i ∈ S, (1+m i)) = ∑ T ∈ S.powerset, ∏ i ∈ T, m i := by
  simpa [add_comm] using Finset.prod_add_one (f := m) S

/-- Every chosen squarefree coefficient has exactly its own mark weight.
Extraction is from nonnegative coefficientwise prices, never from a
comparison of numerically ordered signed generating functions. -/
theorem distinguishable_mark_extract {ι : Type*} (S : Finset ι)
    (a : Finset ι → ℝ) (w : ι → ℝ) (C : ℝ) (T : Finset ι)
    (hT : T ⊆ S) (ha : ∀ U, 0 ≤ a U) (hw : ∀ i, 0 < w i)
    (hC : (∑ U ∈ S.powerset, a U * ∏ i ∈ U, w i) ≤ C) :
    a T ≤ C/(∏ i ∈ T, w i) := by
  have hpos : 0 < ∏ i ∈ T, w i := Finset.prod_pos fun i _ => hw i
  apply (le_div_iff₀ hpos).2
  exact (Finset.single_le_sum
    (f := fun U : Finset ι => a U * (∏ i ∈ U, w i))
    (fun U _ => mul_nonneg (ha U) (Finset.prod_nonneg fun i _ => (hw i).le))
    (Finset.mem_powerset.mpr hT)).trans hC

/-- Proof-only t can be made positive yet arbitrarily small to preserve
strict pre-existing value margin. No physical source normalization
is modified. -/
theorem strict_mark_margin {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (v C : ℝ) (hb : ∀ i, 0 ≤ b i) (hstrict : v < C) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v + t*(∑ i ∈ S, b i) < C := by
  let B := ∑ i ∈ S, b i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  have hpos : 0 < 2*(B+1) := by linarith
  let t : ℝ := min 1 ((C-v)/(2*(B+1)))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hpos)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (C-v)/(2*(B+1)) := min_le_right _ _
  have htprod : t*(2*(B+1)) ≤ C-v := (le_div_iff₀ hpos).1 ht2
  refine ⟨t,ht,ht1,?_⟩
  change v+t*B < C
  nlinarith [mul_nonneg ht.le hB]

/-- Independent per-mark weights multiply; if every selected mark
has radius t, the exact extraction denominator is t to label count. -/
theorem constant_mark_weight {ι : Type*} (S : Finset ι) (t : ℝ) :
    (∏ _i ∈ S, t) = t^S.card := Finset.prod_const _

/-- Monomial degree and row-count costs multiply without double use of
the same reserve. If one factor pays B per slot and another R, d slots
pay (BR)^d. -/
theorem row_radius_product (B R : ℝ) (d : ℕ) :
    B^d*R^d = (B*R)^d := (mul_pow B R d).symm

theorem row_radius_extraction (B R C : ℝ) (d : ℕ)
    (hB : 0 < B) (hR : 0 < R) (a : ℝ)
    (h : a*B^d*R^d ≤ C) :
    a ≤ C/((B*R)^d) := by
  apply (le_div_iff₀ (pow_pos (mul_pos hB hR) d)).2
  rw [mul_pow, ← mul_assoc]
  exact h

theorem crossingCount_false {R : Type*} (L : List (PairMark R)) :
    crossingCount false L = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [crossingCount, crossBit, ih]

/-- The sign exponent depends only on the number of odd marks:
exactly one crossing for each pair of selected odd labels. -/
theorem pairCrossCount_choose {R : Type*} (L : List (PairMark R)) :
    pairCrossCount L = (crossingCount true L).choose 2 := by
  induction L with
  | nil => simp [pairCrossCount, crossingCount]
  | cons a L ih =>
    cases h : a.odd
    · simp [pairCrossCount, crossingCount, crossBit, h, crossingCount_false, ih]
    · simp only [pairCrossCount, crossingCount, crossBit, h, Bool.and_self, ite_true, ih]
      rw [Nat.add_comm 1, Nat.choose_succ_left _ _ (by decide : 0 < 2)]
      norm_num
      omega

/-- All powers from the square onward vanish; the mark exponential is
therefore 1+marker*payload in any finite polynomial expansion. -/
theorem paired_higher_zero {R : Type*} [Ring R] (a x : R) (p : Bool) (k : ℕ)
    (ha : a*a = 0) (h : x*a = phase R p p*(a*x)) :
    (a*x)^(2+k) = 0 := by
  rw [pow_add, pow_two, paired_square_zero a x p ha h, zero_mul]

/-- Complete mark product overhead, useful when a strict margin is
multiplicative rather than linear. -/
theorem mark_product_overhead {ι : Type*} (S : Finset ι)
    (b : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) (hb : ∀ i, 0 ≤ b i) :
    (∏ i ∈ S, (1+t*b i)) ≤ Real.exp (t*(∑ i ∈ S, b i)) := by
  calc
    _ ≤ ∏ i ∈ S, Real.exp (t*b i) := Finset.prod_le_prod₀
      (fun i _ => by linarith [mul_nonneg ht (hb i)])
      (fun i _ => by linarith [Real.add_one_le_exp (t*b i)])
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]

theorem strict_multiplicative_mark_margin {ι : Type*} (S : Finset ι)
    (b : ι → ℝ) (v C δ : ℝ) (hv : 0 ≤ v) (hδ : 0 < δ)
    (hb : ∀ i, 0 ≤ b i) (hC : v*Real.exp δ < C) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      v*(∏ i ∈ S, (1+t*b i)) < C := by
  obtain ⟨t,ht,ht1,hsmall⟩ := strict_mark_margin S b 0 δ hb hδ
  refine ⟨t,ht,ht1,?_⟩
  have h := mark_product_overhead S b t ht.le hb
  have h' : Real.exp (t*(∑ i ∈ S, b i)) ≤ Real.exp δ :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left (h.trans h') hv).trans_lt hC

/-- Generic d-slot row-cost bound, before exterior signed collection.
The row labels may represent arbitrary admissible source multiplets. -/
theorem arbitrary_degree_row_bound {ι : Type*} [Fintype ι] (d : ℕ)
    (M : Fin d → ι → ℂ) (B : ℝ)
    (_hB : 0 ≤ B) (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ B) :
    (∑ f : Fin d → ι, ‖∏ i, M i (f i)‖) ≤ B^d := by
  classical
  simp_rw [Complex.norm_prod]
  have hsum := Fintype.prod_sum (κ := fun _ : Fin d => ι) (fun i j => ‖M i j‖)
  rw [← hsum]
  calc
    _ ≤ ∏ _i : Fin d, B := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun i _ => hrow i)
    _ = _ := by simp

theorem combined_mark_row_extraction (a t B R C : ℝ) (k d : ℕ)
    (ht : 0 < t) (hB : 0 < B) (hR : 0 < R)
    (h : a*t^k*B^d*R^d ≤ C) :
    a ≤ C/(t^k*(B*R)^d) := by
  apply (le_div_iff₀ (mul_pos (pow_pos ht k) (pow_pos (mul_pos hB hR) d))).2
  simpa only [mul_pow, ← mul_assoc] using h

#print axioms crossingCount_false
#print axioms pairCrossCount_choose
#print axioms paired_higher_zero
#print axioms mark_product_overhead
#print axioms strict_multiplicative_mark_margin
#print axioms arbitrary_degree_row_bound
#print axioms combined_mark_row_extraction

#print axioms signPow_comm
#print axioms phase_sq
#print axioms paired_two_normal
#print axioms paired_square_zero
#print axioms even_pairs_commute
#print axioms payload_through_markers
#print axioms ordered_mark_normal_form
#print axioms exact_subset_expansion
#print axioms distinguishable_mark_extract
#print axioms strict_mark_margin
#print axioms constant_mark_weight
#print axioms row_radius_product
#print axioms row_radius_extraction
end WardMarks
