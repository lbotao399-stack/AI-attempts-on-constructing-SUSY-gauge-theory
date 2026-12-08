import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CenterTransportAlgebra

-- Incidence: each of at least seven plaquettes contributes to two axes.
theorem seven_face_axis (a b c d : ℕ) (h : 14 ≤ a+b+c+d) :
    4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c ∨ 4 ≤ d := by omega

-- The four disjoint cube witnesses each use one or both plaquette axes;
-- the same-plane pair already uses both.
theorem six_face_axis (a b : ℕ) (h : 4 ≤ a+b) :
    4 ≤ 2+a ∨ 4 ≤ 2+b := by omega

theorem cos_lower_at_three_halves :
    (1:ℚ)-(3/2)^2/2+(3/2)^4/24-(3/2)^6/720 > 1/16 := by norm_num

theorem cosine_upper_deficit :
    (1:ℚ)-(1-(3/10)^2/2+(3/10)^4/24) = 17865/400000 := by norm_num

theorem bianchi_energy_exact :
    (1:ℚ)-1/16+4*5*(1-(1-(3/10)^2/2+(3/10)^4/24)) = 7323/4000 := by norm_num

theorem bianchi_kappa_and_physical_margin :
    (15:ℚ)/16*(7323/4000)=109845/64000 ∧
    4*(109845/64000:ℚ)-6=55380/64000 ∧
    0<4*(109845/64000:ℚ)-6 := by norm_num

noncomputable def smoothAbs (δ c : ℝ) : ℝ :=
  δ*(3/8+3/4*(c/δ)^2-1/8*(c/δ)^4)
noncomputable def smoothAbsD (δ c : ℝ) : ℝ :=
  3/2*(c/δ)-1/2*(c/δ)^3
noncomputable def smoothAbsDD (δ c : ℝ) : ℝ :=
  (3/2-3/2*(c/δ)^2)/δ

-- The piecewise even polynomial meets the absolute value branch in C² jets.
-- These are exact endpoint jet values, not an analytic differentiability lemma.
theorem smooth_abs_jets (δ : ℝ) (hδ : 0 < δ) :
    smoothAbs δ δ=δ ∧ smoothAbs δ (-δ)=δ ∧
    smoothAbsD δ δ=1 ∧ smoothAbsD δ (-δ) = -1 ∧
    smoothAbsDD δ δ=0 ∧ smoothAbsDD δ (-δ)=0 := by
  have hd : δ ≠ 0 := ne_of_gt hδ
  unfold smoothAbs smoothAbsD smoothAbsDD
  rw [div_self hd, neg_div, div_self hd]
  norm_num

theorem smooth_abs_even (δ c : ℝ) : smoothAbs δ (-c)=smoothAbs δ c := by
  unfold smoothAbs
  rw [neg_div]
  ring

-- On the common flat chart the force-centering identity itself is exact.
theorem variance_cross (ef eg efg efg' : ℝ)
    (h : efg'=ef*eg) : 2*efg-2*efg'=2*(efg-ef*eg) := by rw [h]; ring

theorem centered_two_copy (x y xp yp : ℝ) :
    (x-xp)*(y-yp)=x*y+xp*yp-x*yp-xp*y := by ring

theorem square_weight_reprice (a β l : ℝ) :
    a^2*β^2*(β^5*l)^4=a^2*β^22*l^4 := by ring

#print axioms seven_face_axis
#print axioms six_face_axis
#print axioms cos_lower_at_three_halves
#print axioms cosine_upper_deficit
#print axioms bianchi_energy_exact
#print axioms bianchi_kappa_and_physical_margin
#print axioms smooth_abs_jets
#print axioms smooth_abs_even
#print axioms variance_cross
#print axioms centered_two_copy
#print axioms square_weight_reprice

end CenterTransportAlgebra
