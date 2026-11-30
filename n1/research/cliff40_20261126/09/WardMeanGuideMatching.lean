import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
namespace WardMeanGuideMatching

/-- Exact four cyclic rotations of an oriented plaquette. The two-edge
inverse suffix is a convenient exact diagonal connector. -/
theorem cycle_second {G : Type*} [Group G] (a b c d : G) :
    a⁻¹ * (a*b*c*d) * a = b*c*d*a := by group

theorem cycle_third {G : Type*} [Group G] (a b c d : G) :
    (c*d) * (a*b*c*d) * (c*d)⁻¹ = c*d*a*b := by group

theorem cycle_fourth {G : Type*} [Group G] (a b c d : G) :
    d * (a*b*c*d) * d⁻¹ = d*a*b*c := by group

/-- The physical 1/8 skew difference is exactly one quarter of
the October curvature coordinate (one half skew difference). -/
theorem quarter_clover {R : Type*} [Field R] [CharZero R] (x : R) :
    (1/8)*x = (1/4)*((1/2)*x) := by ring

/-- All four face parents in the same fixed clover collar stay beyond
the actual 30B stationary-mean threshold at far 32B. -/
theorem far_face (B d D : ℕ) (hB : 100≤B) (hd : d≤2) (hD : 32*B < D+d) :
    30*B < D := by omega

theorem support_seed (B R d s l : ℕ) (hd : d≤R) (hs : s≤32*B)
    (hl : R+32*B≤l) : d+s≤l := by omega

/-- The comparison pays an O(t²) transport correction in addition
to the actual affine defect, before physical 1/g. -/
theorem transport_price (E K M A L rootD t : ℝ)
    :
    K/rootD*E + 2*(2*K*M*t)*(K*(A/L^2)*t/rootD) =
      K*E/rootD + 4*K^2*M*(A/L^2)*t^2/rootD := by ring

/-- Exact add/subtract deterministic guide at warm and cold tags.
This is formal before Wick; physical scalar normalization stays fixed. -/
theorem warm_shift {R : Type*} [AddCommGroup R] (J B Rm Jbar : R) :
    J+B+Rm = Jbar+B+((J-Jbar)+Rm) := by abel

theorem cold_shift {R : Type*} [AddCommGroup R] (F Jbar : R) :
    F = Jbar+(F-Jbar) := by abel

/-- Removing ONLY the deterministic mean contact leaves the dressed
covariance correction exactly once. A and B stand for even contractions,
not the odd coordinates themselves. -/
theorem contact_reference (other mean cross corr : ℝ) :
    -(other+mean+2*cross+corr)/2 =
      -mean/2 + (-other/2-cross-corr/2) := by ring

#print axioms cycle_second
#print axioms cycle_third
#print axioms cycle_fourth
#print axioms quarter_clover
#print axioms far_face
#print axioms support_seed
#print axioms transport_price
#print axioms warm_shift
#print axioms cold_shift
#print axioms contact_reference
end WardMeanGuideMatching
