import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/- Finite algebra/budget reductions for the actual retained-terminal
history. Physical nested source maps, Berezin covariance, and compact
positive history law are source-pinned analytic inputs. -/
namespace GeneratedHistorySourceResponse
open scoped BigOperators

/-- Exact inverse Schur relation without a coisometry assumption. The
rectangular physical factors have analogous typed matrix products. -/
theorem schur_inverse {R : Type*} [Ring R] (Q Qt S M Mi : R)
    (hM : M*S=1+Qt*Q*S) (hI : Mi*M=1) :
    (1-Q*Mi*Qt)*(1+Q*S*Qt)=1 := by
  have h : Mi*(1+Qt*Q*S)=S := by rw [←hM,←mul_assoc,hI,one_mul]
  have h' : Mi+Mi*Qt*Q*S=S := by
    simpa only [mul_add,mul_one,mul_assoc] using h
  calc
    _ = 1 + Q*(S-(Mi+Mi*Qt*Q*S))*Qt := by noncomm_ring
    _ = 1 := by rw [h',sub_self,mul_zero,zero_mul,add_zero]

/-- The geometric accumulation of correlated site-diagonal noise is at
most one half, requiring only Q to be a contraction. -/
theorem noise_margin (n L : ℝ) (hn : n≤1/2) (hL : 3≤L) :
    (1+n)/L≤1/2 := by
  have hp : 0<L := by linarith
  apply (div_le_iff₀ hp).2
  linarith

/-- Nested complete row price cancels the b^4 original fine-site census
against the two actual b^-2 transport legs. -/
theorem nested_row (b A : ℝ) (hb : 0<b) :
    b^4*(b^2)⁻¹*(b^2)⁻¹*(A/b)=A/b := by
  field_simp

/-- A late positive-mass history has strict covariance row at unchanged
source radii, irrespective of an independent smallness test on W. -/
theorem late_cov_gate (b A : ℝ) (hb : 0<b) (h : 4*A≤b) :
    1/2+A/b≤3/4 ∧ 1/2+A/b<1 := by
  have ha : A/b≤1/4 := (div_le_iff₀ hb).2 (by linarith)
  constructor <;> linarith

theorem inverse_budget (q : ℝ) (_h0 : 0≤q) (hq : q≤3/4) :
    q/(1-q)≤3 := by
  have hp : 0<1-q := by linarith
  apply (div_le_iff₀ hp).2
  linarith

/-- Conditional mean sign from the joint inverse block identity. -/
theorem conditional_mean {R : Type*} [Ring R] (A Ai B H Ht Hti : R)
    (h : A*H+B*Ht=0) (ha : Ai*A=1) (ht : Ht*Hti=1) :
    H*Hti=-(Ai*B) := by
  have hx : H+Ai*B*Ht=0 := by
    have h0 := congrArg (fun x=>Ai*x) h
    simpa only [mul_add,←mul_assoc,ha,one_mul,mul_zero] using h0
  have h1 := congrArg (fun x=>x*Hti) hx
  rw [add_mul,mul_assoc (Ai*B) Ht Hti,ht,mul_one,zero_mul] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- Coefficient extraction from a single chosen degree of a true
nonnegative weighted budget. -/
theorem weighted_extract (a : ℕ→ℝ) (n j : ℕ) (s C : ℝ)
    (hs : 0<s) (hj : j<n) (ha : ∀ k, 0≤a k)
    (h : ∑ k ∈ Finset.range n, a k*s^k≤C) : a j≤C/s^j := by
  have hp : 0<s^j := pow_pos hs j
  apply (le_div_iff₀ hp).2
  have hx : a j*s^j ≤ ∑ k∈Finset.range n,a k*s^k :=
    Finset.single_le_sum (fun i _=>mul_nonneg (ha i) (pow_nonneg hs.le i))
      (Finset.mem_range.mpr hj)
  exact hx.trans h

/-- Per-slot weighted Wick/shift price is multiplicative under the
binomial split into covariance pairs vs actual mean slots. -/
theorem slot_split (p : ℕ) (s m H : ℝ) (hs : 0≤s) (hm : 0≤m)
    (hH : s+m≤H) :
    (s+m)^p≤H^p := pow_le_pow_left₀ (add_nonneg hs hm) hH p

/-- Exact flat physical complete scalar-row dilation, contrasted with
the contracting Hilbert norm, without changing source weights. -/
theorem flat_dilation (L r : ℝ) (hL : 0<L) :
    L^4*(L^2*Real.sqrt L)⁻¹*r = L*Real.sqrt L*r := by
  have hs : 0<Real.sqrt L := Real.sqrt_pos.2 hL
  field_simp
  rw [Real.sq_sqrt hL.le]

#print axioms schur_inverse
#print axioms noise_margin
#print axioms nested_row
#print axioms late_cov_gate
#print axioms inverse_budget
#print axioms conditional_mean
#print axioms weighted_extract
#print axioms slot_split
#print axioms flat_dilation
end GeneratedHistorySourceResponse
