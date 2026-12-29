import XuGap.OriginalU05WickWitness851
import Mathlib.Analysis.SpecificLimits.Basic
open Matrix Filter Topology
namespace XuGap.NativeSchwartz
noncomputable section
theorem originalU05WickRatioLog851 (c l : ℝ) (hl : l ≠ 0) :
    Tendsto (fun q : ℕ => ((q:ℝ)*l+c)/(2*(q:ℝ)*l+c)) atTop (𝓝 (1/2)) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (c/l)
  have hh := ((h.const_add (1:ℝ)).div (h.const_add (2:ℝ)) (by norm_num))
  have heq : ∀ᶠ q : ℕ in atTop,
      (1+c/l/(q:ℝ))/(2+c/l/(q:ℝ)) = ((q:ℝ)*l+c)/(2*(q:ℝ)*l+c) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [div_div,show (1:ℝ)+c/(l*(q:ℝ)) = ((q:ℝ)*l+c)/(l*(q:ℝ)) by field_simp; ring,
      show (2:ℝ)+c/(l*(q:ℝ)) = (2*(q:ℝ)*l+c)/(l*(q:ℝ)) by field_simp; ring]
    rw [div_div_div_cancel_right₀ (mul_ne_zero hl hq0)]
  exact (by simpa using hh.congr' heq)
theorem originalU05WickNormalizedRatioLimit851 {n : Type*} [Fintype n] [DecidableEq n]
    (S R D : ℕ → Matrix n n ℂ) (M A : Matrix n n ℂ)
    (hS : Tendsto S atTop (𝓝 M)) (hR : Tendsto R atTop (𝓝 M))
    (hD : Tendsto D atTop (𝓝 A))
    (hM : M.det ≠ 0) (hComm : M*A = A*M) :
    Tendsto (fun k => D k*S k*D k*(R k)⁻¹) atTop (𝓝 (A*A)) := by
  have hI : ContinuousAt (Inv.inv : Matrix n n ℂ → _) M :=
    continuousAt_matrix_inv M (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hM)
  have ht := ((hD.mul hS).mul hD).mul (hI.tendsto.comp hR)
  have he : A*M*A*M⁻¹ = A*A := by
    rw [Matrix.mul_assoc A M A,hComm,←Matrix.mul_assoc A A M,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),Matrix.mul_one]
  exact he ▸ ht
theorem originalU05WickBothDistancesLimit851 {n : Type*} [Fintype n] [DecidableEq n]
    (S R S' R' D : ℕ → Matrix n n ℂ) (M M' A : Matrix n n ℂ)
    (hS : Tendsto S atTop (𝓝 M)) (hR : Tendsto R atTop (𝓝 M))
    (hS' : Tendsto S' atTop (𝓝 M')) (hR' : Tendsto R' atTop (𝓝 M'))
    (hD : Tendsto D atTop (𝓝 A))
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hComm : M*A = A*M) (hComm' : M'*A = A*M') :
    Tendsto (fun k => (D k*S k*D k*(R k)⁻¹)*(D k*S' k*D k*(R' k)⁻¹))
      atTop (𝓝 ((A*A)*(A*A))) :=
  (originalU05WickNormalizedRatioLimit851 S R D M A hS hR hD hM hComm).mul
    (originalU05WickNormalizedRatioLimit851 S' R' D M' A hS' hR' hD hM' hComm')
#print axioms originalU05WickRatioLog851
#print axioms originalU05WickNormalizedRatioLimit851
#print axioms originalU05WickBothDistancesLimit851
end
end XuGap.NativeSchwartz
