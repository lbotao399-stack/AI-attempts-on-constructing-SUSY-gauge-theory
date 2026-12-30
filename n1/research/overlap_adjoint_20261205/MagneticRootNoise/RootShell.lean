import RootFilter

/-!
# Sharp inverse-sixth tail in four dimensions by summing the integer shells
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualNativeInverseSum (R4 radius_mem box_nested shell_card_bound
  invRadius invRadius_nonneg liftFreq liftFreq_inj liftFreq_mem liftFreq_radius_pos freq_comparison)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)


theorem rootShell.cost (n : ℕ) :
    (∑ r ∈ ActualNativeInverseSum.box (n+1) \ ActualNativeInverseSum.box n, invRadius r ^ 3) ≤
        160 / ((n:ℝ)+1)^2 - 160 / ((n:ℝ)+1+1)^2 := by
  have shell (r : R4) (hr : r ∈ ActualNativeInverseSum.box (n+1) \ ActualNativeInverseSum.box n) : invRadius r ^ 3 =
      ((((n:ℝ)+1)^2)⁻¹)^3 := by
    have p := mem_sdiff.mp hr
    have a := (radius_mem r _).mp p.1
    have b := mt (radius_mem r n).mpr p.2
    have e : ActualNativeInverseSum.radius r = n+1 := by omega
    simp only [invRadius,e,Nat.cast_succ]
  rw [sum_congr rfl shell,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (shell_card_bound n) (by positivity)).trans ?_
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem rootShell.tail (k n : ℕ) :
    (∑ r ∈ ActualNativeInverseSum.box n \ ActualNativeInverseSum.box k, invRadius r ^ 3) ≤ 160 / ((k:ℝ)+1)^2 := by
  have sub {i j : ℕ} (e : i ≤ j) : ActualNativeInverseSum.box i ⊆ ActualNativeInverseSum.box j :=
    fun r p => (radius_mem r j).mpr (((radius_mem r i).mp p).trans e)
  rcases le_total n k with a|a
  · rw [sdiff_eq_empty_iff_subset.mpr (sub a),sum_empty]
    positivity
  have u : (∑ r ∈ ActualNativeInverseSum.box n \ ActualNativeInverseSum.box k, invRadius r ^ 3) ≤
      160 / ((k:ℝ)+1)^2 - 160 / ((n:ℝ)+1)^2 := by
    induction n, a using Nat.le_induction with
    | base => simp
    | succ n a ih =>
      have t := rootShell.cost n
      rw [sum_sdiff_eq_sub (box_nested n)] at t
      rw [sum_sdiff_eq_sub (sub a)] at ih
      rw [sum_sdiff_eq_sub (sub (a.trans n.le_succ)),Nat.cast_succ]
      linarith only [ih,t]
  exact u.trans (sub_le_self _ (by positivity))

variable [NeZero n] {R : ℝ}

theorem rootShell.outside (n : ℕ) [NeZero n] (p : 0 < R) :
    (∑ l ∈ (univ : Finset (FlatSite n)).filter (fun l => ¬ siteRadius l ≤ R),
      invRadius (liftFreq l) ^ 3) ≤ 160 / R^2 := by
  let s := (univ : Finset (FlatSite n)).filter (fun l => ¬ siteRadius l ≤ R)
  have a : s.image liftFreq ⊆ ActualNativeInverseSum.box n \ ActualNativeInverseSum.box ⌊R⌋₊ := by
    intro z h
    obtain ⟨l,b,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨liftFreq_mem l,fun e => (mem_filter.mp b).2 ?_⟩
    change (ActualNativeInverseSum.radius (liftFreq l) : ℝ) ≤ R
    exact (Nat.cast_le.mpr ((radius_mem _ _).mp e)).trans (Nat.floor_le p.le)
  rw [←sum_image (f:=fun r => invRadius r ^ 3) (fun _ _ _ _ e => liftFreq_inj e)]
  refine (sum_le_sum_of_subset_of_nonneg a
    (fun r _ _ => pow_nonneg (invRadius_nonneg r) 3)).trans ?_
  exact (rootShell.tail _ _).trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos p)
    (pow_le_pow_left₀ p.le (Nat.lt_floor_add_one R).le 2))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootShell.cost
#print axioms XuGap.MagneticGrid.Centered.rootShell.tail
#print axioms XuGap.MagneticGrid.Centered.rootShell.outside

/-!
# Low and high frequency bounds with the original unnormalized Fourier sum
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualNativeInverseSum (R4 radius radius_mem box_nested shell_card_bound
  invRadius invRadius_nonneg liftFreq liftFreq_inj liftFreq_mem liftFreq_radius_pos freq_comparison)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)

variable [NeZero n]

omit [NeZero n] in
theorem rootWeight.symbol (l : FlatSite n) : freqEnergy l ≤ 16 := by
  unfold freqEnergy
  linarith only [(NativeOverlapGradientSymbol947.wilsonT_bounds
    (NativeSmoothBandGradient947.centeredMomentum l)).2]

theorem rootWeight.radius (l : FlatSite n) :
    (freqEnergy l)⁻¹ ≤ ((n:ℝ)^2/16) * invRadius (liftFreq l) := by
  by_cases e : l = 0
  · rw [e,energy_center,inv_zero]
    exact mul_nonneg (by positivity) (invRadius_nonneg _)
  have ha : (0:ℝ)<ActualNativeInverseSum.radius (liftFreq l) := by
    exact_mod_cast liftFreq_radius_pos l e
  unfold invRadius freqEnergy
  rw [←div_eq_mul_inv,←one_div]
  apply (div_le_div_iff₀ (freq_positive l e) (sq_pos_of_pos ha)).mpr
  linarith only [freq_comparison l]

theorem rootWeight.low (l : FlatSite n) (k : ℕ) :
    (freqEnergy l)⁻¹ * rootFejer (freqEnergy l) k ^ 2 ≤
      ((n:ℝ)^2/16) * (siteRadius l)⁻¹^2 := by
  obtain ⟨a,b,_⟩ := rootFejer.bounds (freqEnergy_nonneg l) (rootWeight.symbol l) k
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 2)
    (inv_nonneg.mpr (freqEnergy_nonneg l))
  rw [one_pow,mul_one] at w
  rw [inv_pow]
  exact w.trans (rootWeight.radius l)

theorem rootWeight.high (l : FlatSite n) (k : ℕ) :
    (freqEnergy l)⁻¹ * rootFejer (freqEnergy l) k ^ 2 ≤
      ((16 / ((2:ℝ)^k)^2)^2 * ((n:ℝ)^2/16)^3) * invRadius (liftFreq l)^3 := by
  by_cases e : l = 0
  · rw [e,energy_center,inv_zero,zero_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (invRadius_nonneg _) 3)
  have a : 0 < freqEnergy l := freq_positive l e
  have u := (rootFejer.bounds a.le (rootWeight.symbol l) k).1
  have h := rootFejer.tail a (rootWeight.symbol l) k
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u h 2) (inv_pos.mpr a).le).trans ?_
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr a).le
    (rootWeight.radius l) 3) (sq_nonneg (16 / ((2:ℝ)^k)^2))
  linarith only [t]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootWeight.symbol
#print axioms XuGap.MagneticGrid.Centered.rootWeight.radius
#print axioms XuGap.MagneticGrid.Centered.rootWeight.low
#print axioms XuGap.MagneticGrid.Centered.rootWeight.high
