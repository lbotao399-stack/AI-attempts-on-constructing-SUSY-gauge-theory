-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Gain.Resolve

set_option autoImplicit false
noncomputable section
namespace YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse
open Lattice RG Pressure Tree Wilson Finset
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Animals
open MeasureTheory ProbabilityTheory Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open Height Input Org Supply Pane Slide
open Push.PriceCompiler Progress.DirectedRecipe Jams Apse Empire Time Roof Chord Ovens
open FullVolume.Ray FullVolume.Urns FullVolume.Amp Pass Tent
open scoped BigOperators

variable {G : Gauge} {X : Metals G} {D : Rolls X.p} {A : Alloy X D} {R : Roost.Factor A}
variable {v q d t t' : ℝ} {N n : ℕ} {L : Lyrics R t t}
variable (Φ : Plato L q v d t') (O : Ops L N n) (p p' : Contest N n L)

/-- At each level retain the sum of the two physical square-root coordinates
    when converting the telescoped inverse coupling back to `ran`. -/
theorem scalar_distance (i : Fin (N+1)) :
    (17/10 : ℝ)*‖ran p p' i‖ ≤ ‖bonusB p'-bonusB p‖/brace A.B.a 0 + weightA Φ O p p'/32 := by
  let u := weightA Φ O p p'
  let r := brace A.B.a i
  let δ := bonusB p' - bonusB p
  have hr : 0 < r := braceP Φ i
  have hδ : 0 ≤ ‖δ‖ := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have hsum : (17/10 : ℝ) ≤ p'.due i + p.due i := by
    linarith only [(dueP Φ p' i).1, (dueP Φ p i).1]
  have hprice : ‖p'.beta i-p.beta i‖ ≤ ‖δ‖ + r*(u/32) := by
    rw [strideB p p' i]
    apply (norm_sub_le ..).trans
    apply add_le_add_right
    calc
      _ ≤ ∑ k ∈ prior N i, ‖p'.owed k-p.owed k‖ := norm_sum_le ..
      _ ≤ ∑ k ∈ prior N i, stow A.B.a v k * (4*u) := by
        apply sum_le_sum
        intro k _
        exact (beauty Φ O p p' k).2.trans_eq (by dsimp only [u]; ring)
      _ = (∑ k ∈ prior N i, stow A.B.a v k) * (4*u) := (sum_mul ..).symm
      _ ≤ (glint*r) * (4*u) := mul_le_mul_of_nonneg_right ((vault Φ O p).accounts i) (by positivity)
      _ = _ := by unfold glint; ring
  have hmetric : ((17/10 : ℝ)*‖ran p p' i‖)*r ≤ ‖p'.beta i-p.beta i‖ := by
    rw [riseB Φ p p' i, norm_mul, norm_mul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (by linarith only [hsum] : 0 ≤ p'.due i + p.due i)]
    calc
      _ = (brace A.B.a i * ‖ran p p' i‖)*(17/10) := by dsimp only [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hr.le (norm_nonneg _))
  calc
    _ ≤ (‖δ‖+r*(u/32))/r := (le_div_iff₀ hr).mpr (hmetric.trans hprice)
    _ = ‖δ‖/r + u/32 := by field_simp
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left hδ (braceP Φ 0) (Φ.largeG.pride i)) _

/-- Quantitative inverse shooting distance, on the entire retained interval. -/
theorem track_sharp : weightA Φ O p p' ≤ (160/267 : ℝ)*‖bonusB p'-bonusB p‖/brace A.B.a 0 := by
  let u := weightA Φ O p p'
  let d₀ := ‖bonusB p'-bonusB p‖ / brace A.B.a 0
  have h₀ : 0 ≤ d₀ := div_nonneg (norm_nonneg _) (braceP Φ 0).le
  have hu : 0 ≤ u := norm_nonneg _
  let H := max ((10/17 : ℝ)*(d₀+u/32)) (u/16)
  have hH : 0 ≤ H := (div_nonneg hu (by norm_num : (0:ℝ) ≤ 16)).trans (le_max_right ..)
  have hb : u ≤ H := by
    change weightA Φ O p p' ≤ H
    refine max_le ((pi_norm_le_iff_of_nonneg hH).mpr (fun i => ?_))
      ((pi_norm_le_iff_of_nonneg hH).mpr (Fin.lastCases (motive := fun i => ‖jar Φ O p p' i‖ ≤ H) ?_ ?_))
    · apply le_trans _ (le_max_left ..)
      have hs := scalar_distance Φ O p p' i
      change (17/10:ℝ)*‖ran p p' i‖ ≤ d₀+u/32 at hs
      linarith only [hs]
    · apply le_trans _ (le_max_right ..)
      exact (beauty_last Φ O p p').trans_eq (by unfold glint; dsimp only [u]; ring)
    · intro i
      apply le_trans _ (le_max_right ..)
      exact (beauty Φ O p p' i).1.trans_eq (by unfold glint; dsimp only [u]; ring)
  rw [mul_div_assoc]
  change u ≤ (160/267:ℝ)*d₀
  rcases le_max_iff.mp hb with h | h <;> linarith only [h, h₀]

/-- The submitted global comparison, with its original binder order. -/
theorem track : weightA Φ O p p' ≤ 2*‖bonusB p'-bonusB p‖/brace A.B.a 0 := by
  apply (track_sharp Φ O p p').trans
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (norm_nonneg _) (braceP Φ 0).le)

example : @track = @YM.PhysicalNext.Repeat.Muse.Contest.track := rfl

end YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse

#print axioms YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.scalar_distance
#print axioms YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.track_sharp
#print axioms YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.track
