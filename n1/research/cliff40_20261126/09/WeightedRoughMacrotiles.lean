import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Finite conditional-majorant reductions. Physical joint Haar law,
complete rough-face support, local gap, held-exterior conditional
comparison, and source kernel accounting are analytic inputs. -/
namespace WeightedRoughMacrotiles
open scoped BigOperators

/-- A local numerator and its ACTUAL conditional denominator at the
same held exterior have a relative upper bound independent of F. -/
theorem local_weighted_ratio (F b Q T β gap trial D P S B : ℝ) (N : ℕ)
    (hF : 0 < F) (hb : 0 < b)
    (hQ : F * Real.exp (-β*trial-P-B) * b^N ≤ Q)
    (hT : T ≤ F * Real.exp (-β*gap+P+D+S)) :
    T/Q ≤ Real.exp (-β*(gap-trial)+2*P+D+S+B+(N:ℝ)*Real.log (1/b)) := by
  let u := -β*gap+P+D+S
  let v := -β*trial-P-B
  have hlow : 0 < F*Real.exp v*b^N := mul_pos (mul_pos hF (Real.exp_pos _)) (pow_pos hb _)
  have hQpos : 0 < Q := hlow.trans_le hQ
  have hratio : T/Q ≤ (F*Real.exp u)/(F*Real.exp v*b^N) := by
    apply (div_le_div_iff₀ hQpos hlow).2
    exact (mul_le_mul_of_nonneg_right hT hlow.le).trans (mul_le_mul_of_nonneg_left hQ (mul_pos hF (Real.exp_pos _)).le)
  have hpow : b^N = Real.exp ((N:ℝ)*Real.log b) := by
    rw [Real.exp_nat_mul,Real.exp_log hb]
  calc
    _ ≤ (F*Real.exp u)/(F*Real.exp v*b^N) := hratio
    _ = Real.exp u / Real.exp (v+(N:ℝ)*Real.log b) := by
      rw [hpow, mul_assoc, ← Real.exp_add]
      field_simp [ne_of_gt hF,ne_of_gt (Real.exp_pos (v+(N:ℝ)*Real.log b))]
    _ = _ := by
      rw [← Real.exp_sub,one_div,Real.log_inv]
      congr 1
      unfold u v
      ring

/-- Each held-exterior probability bound is applied to the previous
intersection, which is exterior-measurable. Nonindependence is allowed:
the assumption is precisely the integrated conditional inequality. -/
theorem sequential_events (a p : ℕ → ℝ) (n : ℕ)
    (ha : a 0 ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hstep : ∀ i, a (i+1) ≤ p i*a i) :
    a n ≤ ∏ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (hstep n).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ih (hp n))

/-- If every tile pays a scalar exponential probability cost, the
costs add over an arbitrary finite marked set of tiles. -/
theorem exp_product {ι : Type*} (A : Finset ι) (p e : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i) (he : ∀ i ∈ A, p i ≤ Real.exp (e i)) :
    ∏ i ∈ A, p i ≤ Real.exp (∑ i ∈ A, e i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ hp he

/-- Trial, crossing, and entropy/source invoices are separately
paid from the deep-face cost; retain half the bulk exponent. -/
theorem bulk_reserve (β g N trial boundary rest : ℝ)
    (ht : trial ≤ β*g*N/8) (hb : boundary ≤ β*g*N/8)
    (hr : rest ≤ β*g*N/4) :
    -β*g*N+trial+boundary+rest ≤ -β*g*N/2 := by linarith

/-- A deterministic full source norm on the union of disjoint tile
source indices can be charged after the exact scalar event estimate. -/
theorem weighted_cluster (a W α C N : ℝ) (_ha : 0 ≤ a)
    (hW : W ≤ Real.exp (C*N)*a)
    (hprob : a ≤ Real.exp (-α*N)) :
    W ≤ Real.exp (-(α-C)*N) := by
  calc
    _ ≤ Real.exp (C*N)*a := hW
    _ ≤ Real.exp (C*N)*Real.exp (-α*N) := mul_le_mul_of_nonneg_left hprob (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A finite witness union bound: each assignment forces at least
m distinct independent noise labels. Count at most N assignments. -/
theorem noise_witness_union {ι : Type*} (A : Finset ι) (p : ℝ)
    (m N : ℕ) (k : ι → ℕ) (hN : A.card ≤ N) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hk : ∀ a ∈ A, m ≤ k a) :
    ∑ a ∈ A, p^(k a) ≤ (N:ℝ)*p^m := by
  calc
    _ ≤ ∑ _a ∈ A, p^m := Finset.sum_le_sum fun a ha => pow_le_pow_of_le_one hp hp1 (hk a ha)
    _ = (A.card:ℝ)*p^m := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (pow_nonneg hp _)

/-- If four compact noise chords are each below τ/8, the fine
part of the comparator must carry at least half the defect. -/
theorem fine_witness_half (τ fine g1 g2 g3 g4 : ℝ)
    (hgap : τ ≤ fine+g1+g2+g3+g4)
    (h1 : g1 ≤ τ/8) (h2 : g2 ≤ τ/8) (h3 : g3 ≤ τ/8) (h4 : g4 ≤ τ/8) :
    τ/2 ≤ fine := by linarith

#print axioms local_weighted_ratio
#print axioms sequential_events
#print axioms exp_product
#print axioms bulk_reserve
#print axioms weighted_cluster
#print axioms noise_witness_union
#print axioms fine_witness_half
end WeightedRoughMacrotiles
