import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Finite and scalar reductions for actual_local_source_budget.md, #138 C15,
pinned input c64603920bde112039193f27b9392c11a34f9faa.
The physical Haar law, Pfaffian identity, even block combinatorics and
holomorphy are supplied by the accompanying mathematical proof.
-/
namespace FiniteSourceBudget

theorem normalized_majorant (E : ℝ) (hE : E ≤ 3/2) :
    1/2 ≤ 2-E ∧ E/(2-E) ≤ 3 := by
  have hp : 0 < 2-E := by linarith
  constructor
  · linarith
  · apply (div_le_iff₀ hp).2
    linarith

theorem calibrated_difference (E q : ℝ)
    (hq : 0 ≤ q) (hE : E ≤ 3/2) (heq : E-1 ≤ 2*q) :
    2*(E-1)/(2-E) ≤ 8*q := by
  have hp : 0 < 2-E := by linarith
  apply (div_le_iff₀ hp).2
  have hu := mul_le_mul_of_nonneg_left (show 1/2 ≤ 2-E by linarith) (show 0 ≤ 8*q by positivity)
  linarith only [heq,hu]

theorem calibration_budget (q d D b p r eps : ℝ)
    (hD : 0 ≤ D) (hq : q=4*b*p*r) (hd : d≤8*q)
    (hr : 32*b*p*D*r≤eps) :
    d*D≤eps := by
  have h := mul_le_mul_of_nonneg_right hd hD
  rw [hq] at h
  calc
    d*D ≤ (8*(4*b*p*r))*D := h
    _ = 32*b*p*D*r := by ring
    _ ≤ eps := hr

theorem denominator_nonzero (a E : ℝ) (ha : 2-E ≤ a) (hE : E ≤ 3/2) :
    1/2 ≤ a ∧ 0 < a := by
  constructor <;> linarith

theorem two_product_difference (a b c d q e : ℝ)
    (hq : 0 ≤ q) (he : 0 ≤ e)
    (hab : |a-b|≤e) (hcd : |c-d|≤e)
    (ha : |a|≤q) (hd : |d|≤q) :
    |a*c-b*d| ≤ 2*q*e := by
  calc
    |a*c-b*d| = |a*(c-d)+(a-b)*d| := by congr 1; ring
    _ ≤ |a*(c-d)|+|(a-b)*d| := abs_add_le _ _
    _ = |a| * |c-d| + |a-b| * |d| := by rw [abs_mul,abs_mul]
    _ ≤ q*e+e*q := add_le_add
      (mul_le_mul ha hcd (abs_nonneg _) hq)
      (mul_le_mul hab hd (abs_nonneg _) he)
    _ = _ := by ring

/-- Each of j ordered gauge directions receives length τ/(2j). -/
theorem half_tube_sum {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (tau : ℝ) (hs : s.Nonempty) (ha : ∀ i ∈ s, a i > 0) :
    (∑ i ∈ s, a i*(tau/(2*(s.card:ℝ)*a i)))=tau/2 := by
  have hc : (s.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  calc
    (∑ i ∈ s, a i*(tau/(2*(s.card:ℝ)*a i))) =
        ∑ i ∈ s, tau/(2*(s.card:ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : a i ≠ 0 := ne_of_gt (ha i hi)
      field_simp
    _ = (s.card:ℝ)*(tau/(2*(s.card:ℝ))) := by simp
    _ = tau/2 := by field_simp

private theorem prod_abs_bound (l : List ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hl : ∀ a ∈ l, |a|≤q) :
    |l.prod| ≤ q^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.length_cons, abs_mul, pow_succ']
    exact mul_le_mul (hl a (List.mem_cons_self ..))
      (ih (fun b hb => hl b (List.mem_cons_of_mem a hb))) (abs_nonneg _) hq

/-- All-degree telescoping after removing the common b^r factor
    from the product of constituent block coefficients. -/
theorem partition_product_difference (l : List (ℝ×ℝ)) (q e : ℝ)
    (hq : 0 ≤ q) (he : 0 ≤ e)
    (hl : ∀ a ∈ l, |a.1|≤q ∧ |a.2|≤q ∧ |a.1-a.2|≤e) :
    q*|(l.map Prod.fst).prod-(l.map Prod.snd).prod| ≤
       (l.length:ℝ)*e*q^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let A := (l.map Prod.fst).prod
    let B := (l.map Prod.snd).prod
    have ha := hl a (List.mem_cons_self ..)
    have ht := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hd := ih ht
    have hmB : |B| ≤ q^l.length := by
      have hm := prod_abs_bound (l.map Prod.snd) q hq (fun b hb => by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
        exact (ht v hv).2.1)
      simpa [B] using hm
    change q*|a.1*A-a.2*B| ≤ _
    have hsplit : |a.1*A-a.2*B| ≤ q*|A-B|+e*q^l.length := by
      calc
        |a.1*A-a.2*B| = |a.1*(A-B)+(a.1-a.2)*B| := by congr 1; ring
        _ ≤ |a.1*(A-B)|+|(a.1-a.2)*B| := abs_add_le _ _
        _ = |a.1| * |A-B| + |a.1-a.2| * |B| := by rw [abs_mul,abs_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha.1 (abs_nonneg _))
          (mul_le_mul ha.2.2 hmB (abs_nonneg _) he)
    have hh := mul_le_mul_of_nonneg_left hsplit hq
    have hh' := mul_le_mul_of_nonneg_left hd hq
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    change q*|A-B| ≤ _ at hd
    change q*(q*|A-B|) ≤ _ at hh'
    linarith only [hh,hh']

/-- At x=1/2 the nonconstant cosh series has upper bound 6/47;
    the series proof is analytic, this pays both resulting scalar gates. -/
theorem egf_scalar_budget (t : ℝ) (ht : t ≤ 6/47) :
    29/47 ≤ 1-3*t ∧ t/(1-3*t) ≤ 6/29 := by
  have hp : 0 < 1-3*t := by linarith
  constructor
  · linarith
  · apply (div_le_iff₀ hp).2
    linarith

theorem degree_six_calibration_price :
    (1+30*(3:ℚ)+90*(3:ℚ)^2)=901 := by norm_num

#print axioms normalized_majorant
#print axioms calibrated_difference
#print axioms calibration_budget
#print axioms denominator_nonzero
#print axioms two_product_difference
#print axioms half_tube_sum
#print axioms partition_product_difference
#print axioms egf_scalar_budget
#print axioms degree_six_calibration_price
end FiniteSourceBudget
