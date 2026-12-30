import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! Actual fixed-index estimate for the four same-chirality paired
source factors of the commuting whole-height Pfaffian grouping.
The source density is undivided and the integral uses one fixed bare
link/prehistory measure.  The actual signed-source identity and its
critical-probe bound must be supplied by the original marked source. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Overlap.SeaMass.GroupedCharge

/-- Four actual paired subsets S+, S-, Sᶜ+, Sᶜ-. -/
def imbalanceCost (q a b c d : ℝ) : ℝ :=
  |q-a| + |q+b| + |q-c| + |q+d|

theorem cost_total (q a b c d : ℝ)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_hd : 0 ≤ d) :
    a+b+c+d ≤ imbalanceCost q a b c d := by
  unfold imbalanceCost
  have h1 := neg_abs_le (q-a)
  have h2 := le_abs_self (q+b)
  have h3 := neg_abs_le (q-c)
  have h4 := le_abs_self (q+d)
  linarith

theorem cost_tail (q a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4*|q| - (a+b+c+d) ≤ imbalanceCost q a b c d := by
  unfold imbalanceCost
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    linarith [le_abs_self (q-a), le_abs_self (q+b),
      le_abs_self (q-c), le_abs_self (q+d)]
  · rw [abs_of_nonpos hq]
    linarith [neg_abs_le (q-a), neg_abs_le (q+b),
      neg_abs_le (q-c), neg_abs_le (q+d)]

theorem cost_chirality (q a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a+b+c+d + 4 * max 0 (max (q-(a+c)/2) (-q-(b+d)/2))
      ≤ imbalanceCost q a b c d := by
  have h0 := cost_total q a b c d ha hb hc hd
  have h1 : a+b+c+d + 4 * (q-(a+c)/2) ≤ imbalanceCost q a b c d := by
    unfold imbalanceCost
    linarith [le_abs_self (q-a), le_abs_self (q+b),
      le_abs_self (q-c), le_abs_self (q+d)]
  have h2 : a+b+c+d + 4 * (-q-(b+d)/2) ≤ imbalanceCost q a b c d := by
    unfold imbalanceCost
    linarith [neg_abs_le (q-a), neg_abs_le (q+b),
      neg_abs_le (q-c), neg_abs_le (q+d)]
  rcases max_cases 0 (max (q-(a+c)/2) (-q-(b+d)/2)) with h | h
  · rw [h.1]
    linarith
  · rw [h.1]
    rcases max_cases (q-(a+c)/2) (-q-(b+d)/2) with h' | h'
    · rw [h'.1]
      exact h1
    · rw [h'.1]
      exact h2

theorem normalized_cost (q a b c d r t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : a+b+c+d = 2*r) (ht : 0 ≤ t) :
    Real.exp (t*r/2 - t*imbalanceCost q a b c d/4)
      ≤ Real.exp (-t * max 0 (|q|-r)) := by
  apply Real.exp_le_exp.mpr
  have h0 := cost_total q a b c d ha hb hc hd
  have h1 := cost_tail q a b c d ha hb hc hd
  rw [hr] at h0 h1
  rcases max_cases 0 (|q|-r) with h | h
  · rw [h.1]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h0)]
  · rw [h.1]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h1)]

/-- A finite set of actual index sectors, no cutoff-dependent sector count. -/
theorem summable_integer_envelope :
    Summable (fun q : ℤ => Real.exp (-|(q:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ => (Real.exp (-1))^n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  constructor
  · refine h.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
    congr 1; ring
  · refine h.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [abs_neg, abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
    congr 1; ring

theorem finite_sector_sum (S : Finset ℤ) (r t : ℝ) (ht : 1 ≤ t) :
    (∑ q ∈ S, Real.exp (-t * max 0 (|(q:ℝ)|-r)))
      ≤ Real.exp r * ∑' q : ℤ, Real.exp (-|(q:ℝ)|) := by
  calc
    _ ≤ ∑ q ∈ S, Real.exp r * Real.exp (-|(q:ℝ)|) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm : 0 ≤ max 0 (|(q:ℝ)|-r) := le_max_left _ _
      have hmr : |(q:ℝ)|-r ≤ max 0 (|(q:ℝ)|-r) := le_max_right _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) hm]
    _ = Real.exp r * ∑ q ∈ S, Real.exp (-|(q:ℝ)|) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (summable_integer_envelope.sum_le_tsum S (fun q _ => (Real.exp_pos _).le))
      (Real.exp_pos _).le

theorem grouped_sector_sum (S : Finset ℤ) (a b c d r t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : a+b+c+d = 2*r) (ht : 1 ≤ t) :
    (∑ q ∈ S, Real.exp (t*r/2 - t*imbalanceCost (q:ℝ) a b c d/4))
      ≤ Real.exp r * ∑' q : ℤ, Real.exp (-|(q:ℝ)|) := by
  calc
    _ ≤ ∑ q ∈ S, Real.exp (-t * max 0 (|(q:ℝ)|-r)) :=
      Finset.sum_le_sum fun q _ =>
        normalized_cost (q:ℝ) a b c d r t ha hb hc hd hr (by linarith)
    _ ≤ _ := finite_sector_sum S r t ht

section ActualSource
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (Q : Ω → ℤ) (P : Ω → ℝ) (Z : ℝ)

/-- Literal normalized integrals of the undivided original paired source. -/
def sectorSource (q : ℤ) : ℝ :=
  (∫ U, if Q U = q then P U else 0 ∂μ)/Z

/-- The actual fixed-history charge coefficient at the asymmetric proof mass:
P(U) times exp(t (Q(U) - q_T)). No new measure. -/
def signedSource (charge t : ℝ) : ℝ :=
  (∫ U, P U * Real.exp (t*((Q U:ℝ)-charge)) ∂μ)/Z

theorem sector_from_signed (q : ℤ) (charge t C : ℝ)
    (hZ : 0 < Z) (hP : ∀ U, 0 ≤ P U)
    (hI : Integrable (fun U => if Q U = q then P U else 0) μ)
    (htI : Integrable (fun U => P U * Real.exp (t*((Q U:ℝ)-charge))) μ)
    (hprobe : signedSource μ Q P Z charge t ≤ C) :
    sectorSource μ Q P Z q ≤ Real.exp (-t*((q:ℝ)-charge)) * C := by
  let k := Real.exp (t*((q:ℝ)-charge))
  have hk : 0 < k := Real.exp_pos _
  have h : k * (∫ U, if Q U = q then P U else 0 ∂μ)
      ≤ ∫ U, P U * Real.exp (t*((Q U:ℝ)-charge)) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (hI.const_mul k) htI
    intro U
    by_cases hq : Q U = q
    · simp [hq,k,mul_comm]
    · simp [hq,mul_nonneg (hP U) (Real.exp_pos _).le]
  have hprobe' := (div_le_iff₀ hZ).mp hprobe
  have h' : k * (∫ U, if Q U = q then P U else 0 ∂μ) ≤ C*Z := h.trans hprobe'
  have h'' : k * sectorSource μ Q P Z q ≤ C := by
    unfold sectorSource
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hZ).mpr h'
  calc
    _ ≤ C / k := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using h'')
    _ = Real.exp (-t*((q:ℝ)-charge)) * C := by
      rw [show -t*((q:ℝ)-charge) = -(t*((q:ℝ)-charge)) by ring,
        Real.exp_neg]
      unfold k
      ring

theorem sector_absolute_charge (q : ℤ) (charge t C : ℝ)
    (hZ : 0 < Z) (_ht : 0 ≤ t) (hP : ∀ U, 0 ≤ P U)
    (hI : Integrable (fun U => if Q U = q then P U else 0) μ)
    (hpos : Integrable (fun U => P U * Real.exp (t*((Q U:ℝ)-charge))) μ)
    (hneg : Integrable (fun U => P U * Real.exp ((-t)*((Q U:ℝ)-charge))) μ)
    (hp : signedSource μ Q P Z charge t ≤ C)
    (hn : signedSource μ Q P Z charge (-t) ≤ C) :
    sectorSource μ Q P Z q ≤ Real.exp (-t*|(q:ℝ)-charge|) * C := by
  rcases le_total 0 ((q:ℝ)-charge) with h | h
  · rw [abs_of_nonneg h]
    exact sector_from_signed μ Q P Z q charge t C hZ hP hI hpos hp
  · rw [abs_of_nonpos h]
    have hh := sector_from_signed μ Q P Z q charge (-t) C hZ hP hI hneg hn
    rw [show -t * -((q:ℝ)-charge) = -(-t) * ((q:ℝ)-charge) by ring]
    exact hh

end ActualSource

#print axioms Overlap.SeaMass.GroupedCharge.cost_total
#print axioms Overlap.SeaMass.GroupedCharge.cost_tail
#print axioms Overlap.SeaMass.GroupedCharge.cost_chirality
#print axioms Overlap.SeaMass.GroupedCharge.normalized_cost
#print axioms Overlap.SeaMass.GroupedCharge.summable_integer_envelope
#print axioms Overlap.SeaMass.GroupedCharge.finite_sector_sum
#print axioms Overlap.SeaMass.GroupedCharge.grouped_sector_sum
#print axioms Overlap.SeaMass.GroupedCharge.sector_from_signed
#print axioms Overlap.SeaMass.GroupedCharge.sector_absolute_charge

end Overlap.SeaMass.GroupedCharge
