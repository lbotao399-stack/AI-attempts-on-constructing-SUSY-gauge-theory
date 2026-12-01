import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
namespace FullSmearCommonContactObstruction

/-- Exact localization identity for the first inverse correction. -/
theorem recover_precision {R : Type*} [Ring R] (A G D : R)
    (hl : A*G=1) (hr : G*A=1) :
    A*(G*D*G)*A=D := by
  calc
    _ = (A*G)*D*(G*A) := by noncomm_ring
    _ = D := by rw [hl,hr,one_mul,mul_one]

/-- The localized bare row equation forces a genuine coefficient lower. -/
theorem local_contact_lower (M d v : ℝ) (hM : 0<M)
    (h : d≤M^2*v) : d/M^2≤v := by
  apply (div_le_iff₀ (pow_pos hM 2)).2
  simpa only [mul_comm] using h

/-- Six original wedge components dominate a selected transformed one. -/
theorem pair_lower (d a b c e f g : ℝ)
    (h : d≤a+b+c+e+f+g) :
    d/6 ≤ max a (max b (max c (max e (max f g)))) := by
  let m := max a (max b (max c (max e (max f g))))
  have ha : a≤m := le_max_left _ _
  have hb : b≤m := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c≤m := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have he : e≤m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hf : f≤m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hg : g≤m := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  change d/6≤m
  linarith

/-- Weighted support: exact source coefficient cannot be underpriced
by distributing it over signed labels that all contain its whole support. -/
theorem full_support_lower {ι : Type*} (S : Finset ι) (a c : ι→ℝ)
    (w z d : ℝ) (hw : 0≤w) (ha : ∀ i∈S,0≤a i)
    (hc : ∀ i∈S,z≤c i) (hd : d≤∑ i∈S,a i) :
    Real.exp (w*z)*d ≤ ∑ i∈S,Real.exp (w*c i)*a i := by
  calc
    _ ≤ Real.exp (w*z)*(∑ i∈S,a i) :=
      mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
    _ = ∑ i∈S,Real.exp (w*z)*a i := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc i hi) hw)) (ha i hi))

/-- A slice census gives the actual native cover lower independent of
connected-cover refinements. -/
theorem slice_cover (n B cover : ℝ) (hB : 0<B)
    (h : n^3≤cover*B^3) : n^3/B^3≤cover :=
  (div_le_iff₀ (pow_pos hB 3)).2 h

#print axioms recover_precision
#print axioms local_contact_lower
#print axioms pair_lower
#print axioms full_support_lower
#print axioms slice_cover
end FullSmearCommonContactObstruction
