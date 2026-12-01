import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace LiteralAirPercoatFlatGateTransfer

/-- Flat collected restriction and independently priced tail plus error. -/
theorem short_margin (q tail err q' : ℝ) (h : tail+err≤q'-q) :
    q+tail+err≤q' := by linarith

/-- Once-paid short group plus independently expanded long-containing group. -/
theorem grouped_margin (s l : ℝ) (hs : s<1/4) (hl : l<1/4) :
    s+l<1/2 := by linarith

/-- Exact geometric block identity does not require commuting matrices. -/
theorem block_two {R : Type*} [Ring R] (K I₂ : R)
    (hi : (1-K*K)*I₂=1) :
    (1+K)*((1-K)*I₂)=1 := by
  calc
    (1+K)*((1-K)*I₂) = (1-K*K)*I₂ := by noncomm_ring
    _ = 1 := hi

/-- Marking grouped trace factors: number of groups plus one residue
is no greater than twice total length. -/
theorem trace_mark (m k r : ℕ) (hk : 0<k) (hn : 0<k*m+r) :
    m+1≤2*(k*m+r) := by
  have hkm : m≤k*m := by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_iff.mpr hk)
  omega

/-- Product telescope for the leading short/long split (two factors). -/
theorem split_two {R : Type*} [Ring R] (S L : R) :
    (S+L)*(S+L)-S*S = S*L+L*S+L*L := by noncomm_ring

/-- An actual fixed metric short reserve consumes only its own chosen
positive margin, not the physical source radii. -/
theorem reserve_margin (q a b : ℝ) (hq : q<1) (ha : a≤(1-q)/4)
    (hb : b≤(1-q)/4) : q+a+b<1 := by linarith

#print axioms short_margin
#print axioms grouped_margin
#print axioms block_two
#print axioms trace_mark
#print axioms split_two
#print axioms reserve_margin
end LiteralAirPercoatFlatGateTransfer
