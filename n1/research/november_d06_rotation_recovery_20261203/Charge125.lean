import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace D06R125Charge

/-- Fix the articulation, reversing the orientation only. Root Casimir is absent. -/
theorem reverse_rooted_square (j₁ j₄ k₁ k₂ k₃ : ℝ) :
    ((j₄-(k₁+2*k₂+3*k₃)/4)+(j₁-(k₃+2*k₂+3*k₁)/4))/2
      = (j₁+j₄)/2-(k₁+k₂+k₃)/2 := by ring

/-- Two ordinary CG differences at the unshared neighbours of the root suffice. -/
theorem rooted_square_gain (a b c d p q r : ℝ) (hb : b-a≤p)
    (hc : c-d≤r) (hq : 0≤q) :
    (a+b+c+d)/4-(3/4)*(p+q+r) ≤ (a+d)/2-(p+q+r)/2 := by linarith

theorem choose_two_orientations (a b lower : ℝ) (h : lower≤(a+b)/2) :
    lower≤a ∨ lower≤b := by by_contra! hh; linarith [hh.1,hh.2]

/-- Telescoping local single-edge CG inequalities over a once-rooted forest.
The equality counts each parent of a nonroot vertex once; boundary prices
include incidence multiplicity for chords outside the named graph. -/
theorem forest_boundary_charge {ι : Type*} (s : Finset ι)
    (parent children outside charge : ι → ℝ) (top : ℝ)
    (hcg : ∀ i∈s, parent i ≤ children i + outside i + charge i)
    (hinc : (∑ i∈s, parent i) = top + ∑ i∈s, children i) :
    top ≤ (∑ i∈s, outside i) + ∑ i∈s, charge i := by
  have hs := Finset.sum_le_sum hcg
  rw [hinc] at hs
  simp only [Finset.sum_add_distrib] at hs
  linarith

/-- Per-petal squares, extra faces between same-clock petals, shared time faces. -/
theorem butterfly_incidence (x y z : ℝ) (hxy : x ≤ (9/4+1/8)*z)
    (hc : y≤z/4) : x+y≤(21/8)*z := by linarith

theorem same_clock_two_faces (t u : ℝ) :
    (1/4)*t*u ≤ (1/8)*(t^2+u^2) := by nlinarith [sq_nonneg (t-u)]

def cm (w : ℚ) : ℚ := (w+1/w)/2-1
theorem two_tube_budget :
    (406/100:ℚ)/8 * cm (575/100) + 3 * cm (103/100) < 998/1000 := by norm_num [cm]
theorem angular_cost : (501/1000:ℚ)*(21/8)<1316/1000 := by norm_num
theorem forest_release (K H C t l : ℝ) (hk : K ≤ H+C)
    (ht : 0 ≤ t) (hH : 0 ≤ H) (hl : (3/2)*t ≤ l) :
    (3/2)*t*K ≤ l*H+(3/2)*t*C := by
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hk),
    mul_nonneg hH (sub_nonneg.mpr hl)]
theorem final_rate (S β L : ℝ) (hβ : 0<β) (hS : (2141/10000)*β≤S)
    (hL : 1749/1000<L) :
    (3/8)*β < (L+(1/100)/2)*S - 4*(1316/1000)*(1/100)^2*β := by
  have hpos : 0<S := by linarith
  nlinarith [mul_pos hpos (sub_pos.mpr hL)]

#print axioms reverse_rooted_square
#print axioms rooted_square_gain
#print axioms choose_two_orientations
#print axioms forest_boundary_charge
#print axioms butterfly_incidence
#print axioms same_clock_two_faces
#print axioms two_tube_budget
#print axioms angular_cost
#print axioms forest_release
#print axioms final_rate
end D06R125Charge
