import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace HoleyNativeCenterSelector

theorem fill_from_anchor_count (R B c : ℝ) (hB : 0 ≤ B)
    (h : R^2 ≤ c*(2*B+1)^2) : R^2/(2*B+1)^2 ≤ c := by
  have hp : 0 < (2*B+1)^2 := by positivity
  exact (div_le_iff₀ hp).2 h

theorem no_fixed_cover_factor (x c c' K : ℝ) (hx : 0 < x) (hK : 0 ≤ K)
    (hc : c ≤ 5*x) (hc' : x^2 ≤ 9*c') (hgap : 45*K < x) :
    K*c < c' := by
  have h1 := mul_le_mul_of_nonneg_left hc hK
  have h2 := mul_lt_mul_of_pos_right hgap hx
  nlinarith

theorem reduced_local_character {R : Type*} [CommRing R] {ι : Type*}
    (I : Finset ι) (c f : ι → R) (hf : ∀ i ∈ I, f i = 0) :
    (∑ i ∈ I, c i*f i) = 0 := by
  exact Finset.sum_eq_zero (fun i hi => by rw [hf i hi, mul_zero])

theorem gauge_cumulative (a b g0 g1 g2 : ℝ) :
    (g0+a-g1)+(g1+b-g2)=g0+(a+b)-g2 := by ring

theorem plaquette_cumulative (a b c d gx gy gz gt : ℝ) :
    (gx+a-gy)+(gy+b-gz)-(gt+c-gz)-(gx+d-gt)=a+b-c-d := by ring

theorem exact_flux (α M π : ℝ) (hM : M ≠ 0) (h : α = π/M^2) :
    α*M^2=π := by
  rw [h]
  field_simp [hM]

#print axioms fill_from_anchor_count
#print axioms no_fixed_cover_factor
#print axioms reduced_local_character
#print axioms gauge_cumulative
#print axioms plaquette_cumulative
#print axioms exact_flux
end HoleyNativeCenterSelector
