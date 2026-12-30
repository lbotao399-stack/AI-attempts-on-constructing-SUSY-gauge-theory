import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual Stationary(5),(6) fixed-ratio endpoint error arithmetic.
Uniform finite-history ℓ¹ error is not a common moving-cutoff
pointwise majorant. This captures exactly the geometric top depth and
the physical finite-mesh remainder on the actual stationary history. -/
noncomputable section
open scoped BigOperators
open Finset
namespace Paper.Step12FixedHistoryEndpoint

def gaugeSlope (L:ℝ):ℝ := -(11/(3*Real.pi^2))*Real.log L
def matterSlope (L:ℝ):ℝ := (2/(3*Real.pi^2))*Real.log L
def slope (L:ℝ):ℝ := -(3/Real.pi^2)*Real.log L

theorem normalized_slope (L:ℝ) : gaugeSlope L+matterSlope L=slope L ∧
    slope L/4=-(6/(8*Real.pi^2))*Real.log L := by
  constructor <;> simp only [gaugeSlope,matterSlope,slope] <;> field_simp [Real.pi_ne_zero] <;> ring

theorem geom_bound (q:ℝ) (hq0:0≤q) (hq1:q<1) (N:ℕ) :
    (∑ j∈range N,q^j)≤1/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq1)).2
  rw [geom_sum_mul_of_le_one hq1.le]
  linarith [pow_nonneg hq0 N]

/-- The actual cutoff-index error tail has bounded total mass even
though its endpoint moves as N increases. -/
theorem endpoint_l1 (ε:ℕ→ℕ→ℝ) (q t C D:ℝ)
    (hq0:0≤q) (hq1:q<1) (ht0:0≤t) (ht1:t<1)
    (hC:0≤C) (hD:0≤D)
    (hε:∀ N j,j<N→|ε N j|≤C*q^(N-1-j)+D*t^j) (N:ℕ) :
    (∑ j∈range N,|ε N j|)≤C/(1-q)+D/(1-t) := by
  have hr:(∑ j∈range N,q^(N-1-j))=∑ j∈range N,q^j:=by
    exact sum_range_reflect (fun j=>q^j) N
  calc
    _≤∑ j∈range N,(C*q^(N-1-j)+D*t^j):=
      sum_le_sum (fun j hj=>hε N j (mem_range.mp hj))
    _=C*(∑ j∈range N,q^j)+D*(∑ j∈range N,t^j):=by rw [sum_add_distrib,←mul_sum,←mul_sum,hr]
    _≤_:=by
      have h1:=mul_le_mul_of_nonneg_left (geom_bound q hq0 hq1 N) hC
      have h2:=mul_le_mul_of_nonneg_left (geom_bound t ht0 ht1 N) hD
      rw [mul_one_div] at h1 h2
      linarith

theorem prefix_center_bound (m:ℕ→ℝ) (c:ℕ→ℝ) (x lam K:ℝ) (N:ℕ)
    (hc0:c 0=x) (hc:∀ j<N,c (j+1)=c j-m j)
    (hK:∀ s≤N,(∑ j∈range s,|m j-lam|)≤K) (s:ℕ) (hs:s≤N) :
    |c s-(x-s*lam)|≤K := by
  have he:∀ r≤N,c r=x-∑ j∈range r,m j:=by
    intro r hr
    induction r with
    | zero=>simpa using hc0
    | succ r ih=>
      rw [hc r (by omega),ih (by omega),sum_range_succ]
      ring
  rw [he s hs]
  have h:(x-(∑ j∈range s,m j))-(x-s*lam)=-(∑ j∈range s,(m j-lam)):=by
    rw [sum_sub_distrib]
    simp only [sum_const,card_range,nsmul_eq_mul]
    ring
  rw [h,abs_neg]
  exact (abs_sum_le_sum_abs _ _).trans (hK s hs)

/-- A true inverse coefficient in the fitted box has a harmonic
bound. The non-summable grade-four correction is allowed to grow
logarithmically, not spuriously charged to the ℓ¹ endpoint error. -/
theorem inv_succ_le_log_diff (x:ℝ) (hx:0<x) :
    1/(x+1)≤Real.log (x+1)-Real.log x := by
  have h:=Real.one_sub_inv_le_log_of_pos (show 0<(x+1)/x by positivity)
  rw [Real.log_div (by positivity : x+1≠0) hx.ne'] at h
  have he:1-((x+1)/x)⁻¹=1/(x+1):=by field_simp; ring
  rwa [he] at h

theorem harmonic_grade_four (x:ℝ) (hx:0<x) (N:ℕ) :
    (∑ j∈range N,1/(x+j+1))≤Real.log (x+N)-Real.log x := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ]
    have h:=inv_succ_le_log_diff (x+N) (by positivity)
    simp only [Nat.cast_succ,←add_assoc]
    linarith

end Paper.Step12FixedHistoryEndpoint

#print axioms Paper.Step12FixedHistoryEndpoint.normalized_slope
#print axioms Paper.Step12FixedHistoryEndpoint.geom_bound
#print axioms Paper.Step12FixedHistoryEndpoint.endpoint_l1
#print axioms Paper.Step12FixedHistoryEndpoint.prefix_center_bound
#print axioms Paper.Step12FixedHistoryEndpoint.inv_succ_le_log_diff
#print axioms Paper.Step12FixedHistoryEndpoint.harmonic_grade_four
