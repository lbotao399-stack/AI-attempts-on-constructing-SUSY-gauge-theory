import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace D06SmoothCollar148
/-- Two different conditional-exterior orthogonalities, not independence of boxes. -/
theorem two_towers {K : Type*} [Ring K] (yy py pp : K)
    (hx : yy-py=0) (hy : py-pp=0) : yy=pp :=
   (sub_eq_zero.mp hx).trans (sub_eq_zero.mp hy)
/-- Quotient derivative minus product of conditional means in scalar notation. -/
theorem score_cov (n z dn dz : ℝ) (hz : z≠0) :
    (dn*z-n*dz)/z^2 = dn/z-(n/z)*(dz/z) := by field_simp
/-- Common macroscopic collar still leaves a fixed fraction of every lag. -/
theorem distance_guard (d b R ell : ℝ) (hd : 15*ell ≤ 16*d)
    (hb : 64*b ≤ ell) (hr : 64*R ≤ ell) :
    7*ell ≤ 8*(d-2*b-2*R) := by linarith
#print axioms two_towers
#print axioms score_cov
#print axioms distance_guard
end D06SmoothCollar148
