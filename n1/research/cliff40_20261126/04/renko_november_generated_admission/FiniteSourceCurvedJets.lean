import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Supplementary finite/scalar controls for finite_source_curved_ordered_jets.md,
#138 C15, original c64603920bde112039193f27b9392c11a34f9faa.
No assertion of actual E6 receipt, analytic curved gauge covariance, or full
physical support theorem beyond the hypotheses of the hand proof.
-/
namespace FiniteSourceCurvedJets

theorem physical_degree (n k1 k2 m dchi d : ℕ)
    (hm : m=k1+2*k2) (hc : dchi=2*n+k1) (hd : d=dchi+m) :
    d≤2*n+2*m := by omega

/-- Actual all-retained-order absorption at fixed finite source quota. -/
theorem grade_absorption (A R s : ℝ) (n m M d : ℕ)
    (hA : 1 ≤ A) (hR : A^2 ≤ R) (hs : 0 < s) (hs1 : s≤1)
    (hm : m≤M) (hd : d≤2*n+2*m) :
    A^d ≤ R^n*s^m*(A^2/s)^M := by
  have hA0 : 0≤A := by linarith
  have hA2 : 1≤A^2 := by nlinarith
  have hD : 1≤A^2/s := (le_div_iff₀ hs).2 (by linarith)
  have hRn : (A^2)^n ≤ R^n := pow_le_pow_left₀ (sq_nonneg _) hR _
  have hDm : (A^2/s)^m ≤ (A^2/s)^M := pow_le_pow_right₀ hD hm
  have hD0 : 0≤A^2/s := by positivity
  calc
    A^d ≤ A^(2*n+2*m) := pow_le_pow_right₀ hA hd
    _ = (A^2)^n*(A^2)^m := by rw [pow_add,pow_mul,pow_mul]
    _ = (A^2)^n*s^m*(A^2/s)^m := by
      rw [div_pow]
      field_simp
    _ ≤ R^n*s^m*(A^2/s)^M := mul_le_mul
      (mul_le_mul_of_nonneg_right hRn (pow_nonneg hs.le _))
      hDm (pow_nonneg hD0 _) (mul_nonneg (pow_nonneg (le_trans (sq_nonneg _) hR) _) (pow_nonneg hs.le _))

theorem old_retained_gate (A tf D eps e : ℝ)
    (ht : 0<tf) (hD : 0<e*D)
    (htf : A^2*tf≤1) (hDfee : A^2*(e*D)≤eps) :
    A^2 ≤ min (1/tf) (eps/(e*D)) := by
  apply le_min
  · apply (le_div_iff₀ ht).2; exact htf
  · exact (le_div_iff₀ hD).2 hDfee

/-- 81 old roots is a cover multiplicity, not a bound on label count. -/
theorem reverse_root_hit {ι : Type*} (N : Finset ι) (a : ι → ℝ) (H : ℝ)
    (hH : 0≤H) (hn : N.card≤81) (ha : ∀ i∈N, a i≤H) :
    ∑ i∈N,a i ≤81*H := by
  calc
    ∑ i∈N,a i ≤ ∑ i∈N,H := Finset.sum_le_sum ha
    _ = (N.card:ℝ)*H := by simp
    _ ≤ 81*H := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hH

/-- Complete product supports cost at most a two-step diameter increase. -/
theorem halo_diameter {d : ℝ} (a b c : ℝ)
    (ha : a≤1) (hb : b≤d) (hc : c≤1) :
    a+b+c ≤ d+2 := by linarith

theorem anchor_polynomial (d D : ℝ) (hd : 0≤d) (hD : 0≤D) :
    1+d+D≤(1+d)*(1+D) := by nlinarith

/-- Relative centered frame reconstruction retains the original compact tube. -/
theorem relative_frame_slack (eps eta delta : ℝ)
    (hd : 0<delta) (he : eps≤delta/65536)
    (hh : eta≤320*delta/65536) :
    12*eta+3*eps < delta/16 := by linarith

#print axioms physical_degree
#print axioms grade_absorption
#print axioms old_retained_gate
#print axioms reverse_root_hit
#print axioms halo_diameter
#print axioms anchor_polynomial
#print axioms relative_frame_slack
end FiniteSourceCurvedJets
