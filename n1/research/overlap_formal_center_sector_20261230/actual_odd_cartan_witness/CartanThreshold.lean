import CartanFaces

/-! A sharp threshold among even sides for this explicit Cartan family. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Real

theorem chord_sine (x : ℝ) (hx : 0 < x) (hp : x ≤ π) :
    x * cos x ≤ sin x ∧ sin x ≤ x := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope sin cos hx continuous_sin.continuousOn
    (fun r _ => Real.hasDerivAt_sin r)
  rw [sin_zero,sub_zero,sub_zero] at e
  have eq := (eq_div_iff hx.ne').mp e
  constructor
  · rw [← eq,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (cos_le_cos_of_nonneg_of_le_pi hc.1.le hp hc.2.le) hx.le
  rw [← eq]
  exact mul_le_of_le_one_left hx.le (cos_le_one _)

theorem eighth_cos_bound : (91:ℝ)/100 < cos (π/8) := by
  rw [cos_pi_div_eight]
  have a : (7:ℝ)/5 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have e := Real.sq_sqrt (show 0 ≤ 2 + √2 by positivity)
  nlinarith [Real.sqrt_nonneg (2+√2)]

theorem cartan_pi_range : 3 ≤ π ∧ π < 10/3 := by
  have hp := Real.pi_pos
  have e := (chord_sine (π/6) (by positivity) (by linarith)).2
  rw [sin_pi_div_six] at e
  refine ⟨by linarith,?_⟩
  have h := (chord_sine (π/8) (by positivity) (by linarith)).1
  have s := mul_le_mul_of_nonneg_right h
    (by linarith [eighth_cos_bound] : 0 ≤ 2*cos (π/8))
  have u := sin_two_mul (π/8)
  have v := cos_two_mul (π/8)
  rw [show 2*(π/8)=π/4 by ring,sin_pi_div_four] at u
  rw [show 2*(π/8)=π/4 by ring,cos_pi_div_four] at v
  have a : √2 < (10:ℝ)/7 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have b : π/8 * (1+√2/2) ≤ √2/2 := by
    rw [show 1+√2/2 = 2*cos (π/8)^2 by linarith]
    linarith
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_right bad (show 0 ≤ 1+√2/2 by positivity)]

theorem cartan_small (N : Side) (hn : 20 ≤ N.val) : strength N < 1/120 := by
  have hn' : (20:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast hn
  apply (div_lt_iff₀ (pow_pos (nPos N) 2)).mpr
  nlinarith [cartan_pi_range.2]

theorem small_side_gap (N : Side) (hn : N.val ≤ 18) :
    (1:ℝ)/240 < sin (strength N/2) := by
  have hp := Real.pi_pos
  have n1 : (1:ℝ) ≤ N.val := by
    have h : 1 ≤ N.val := N.property
    exact_mod_cast h
  have n2 : (N.val:ℝ) ≤ 18 := by exact_mod_cast hn
  have q : π/648 ≤ strength N/2 := by
    unfold strength
    rw [div_div]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)
  have r : strength N/2 ≤ π/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact div_le_self hp.le (by nlinarith)
  have c : 91/100 < cos (π/648) :=
    eighth_cos_bound.trans_le
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith))
  have p := (chord_sine (π/648) (by positivity) (by linarith)).1
  apply lt_of_lt_of_le _ (sin_le_sin_of_le_of_le_pi_div_two (by linarith) r q)
  apply lt_of_lt_of_le _ p
  nlinarith [mul_le_mul_of_nonneg_right cartan_pi_range.1
    (show 0 ≤ cos (π/648) by linarith)]

theorem magnetic_gap (N : Side) (hn : N.val ≤ 18) (m : ℤ)
    (h : m = 1 ∨ m = -1) :
    1/120 < ‖1 - fund (zrot (strength N * (m:ℝ)))‖ := by
  have t := small_side_gap N hn
  have eq := sin_sq_eq_half_sub (strength N/2)
  rw [show 2*(strength N/2) = strength N by ring] at eq
  apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1/120) (norm_nonneg _)).mp
  rw [fund_norm_sq,zrot_trace]
  have e : cos (strength N * (m:ℝ)) = cos (strength N) := by
    rcases h with rfl|rfl <;> simp
  rw [e]
  nlinarith

theorem odd_active (l : Label) (odd : fluxParity l = true) :
    ∃ i j, i < j ∧ form l i j = true := by
  suffices ∀ a b c d e f : Bool, let s : Label := (a,b,c,d,e,f)
      fluxParity s = true → ∃ i j, i < j ∧ form s i j = true by
    exact this l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 odd
  decide +kernel

theorem outside_small (β : ℝ) (N : Side) (hn : N.val ≤ 18) (l : Label)
    (odd : fluxParity l = true) (α : Axis → ℝ) :
    magnetic N l α ∉ tsupport (gaugeDensity β (sheets (form l))) := by
  intro hs
  obtain ⟨i,j,hij,h⟩ := odd_active l odd
  have cap := gauge_support_cap β _ (sheet_label N l).1 _ hs 0 i j hij.ne
  rw [magnetic_corrected, norm_sub_rev] at cap
  have m := flux_sign l i j
  rw [if_pos h] at m
  exact (magnetic_gap N hn _ m).not_ge cap

#print axioms chord_sine
#print axioms eighth_cos_bound
#print axioms cartan_pi_range
#print axioms cartan_small
#print axioms small_side_gap
#print axioms magnetic_gap
#print axioms odd_active
#print axioms outside_small
end Actual1655.EvenFlux
