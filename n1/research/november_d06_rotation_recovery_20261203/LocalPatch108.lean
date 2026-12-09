import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite scalar implications for R108. The Haar disintegration,
geometry of the four-torus and physical comass are the written inputs. -/
namespace D06.LocalPatch108

theorem tilted_probability (b m a e l u : ℝ) (hl : 0 < l) (hm : l ≤ m)
    (ha : a ≤ u*e) (hb : b * m = a) (hn : 0 ≤ b) :
    b ≤ u*e/l := by
  apply (le_div_iff₀ hl).mpr
  calc b*l ≤ b*m := mul_le_mul_of_nonneg_left hm hn
       _ = a := hb
       _ ≤ u*e := ha

theorem edit_budget (c β k : ℝ) (hβ : 0 ≤ β) (hk : k ≤ c*β/16) :
    -(c*β^2/2)+4*β*k ≤ -(c*β^2/4) := by
  nlinarith [mul_le_mul_of_nonneg_left hk hβ]

theorem adversarial_red_budget (J k q t : ℕ) (hq : q ≤ 6*k)
    (hj : J ≤ t+q) (hk : 12*k ≤ J) : J ≤ 2*t := by omega

theorem signed_good_density (e b r g : ℝ) (hb : b ≤ e) (hg : g=1-b)
    (hr : -b ≤ r) (hu : r ≤ b) :
    1-2*e ≤ g+r ∧ g+r ≤ 1 := by constructor <;> linarith

theorem cut_radius (e u v : ℝ) (he : e ≤ 1/16) (hu : u ≤ 1/4+2*e)
    (hv : v ≤ u+5/4*e) : u < 1/2 ∧ v < 1/2 := by constructor <;> linarith

theorem connected_cut_price (e u v : ℝ) (hu : u ≤ 2*(5/4)*e)
    (hv : v ≤ 2*e) : u+v ≤ (9/2)*e := by linarith

#print axioms tilted_probability
#print axioms edit_budget
#print axioms adversarial_red_budget
#print axioms signed_good_density
#print axioms cut_radius
#print axioms connected_cut_price
end D06.LocalPatch108
