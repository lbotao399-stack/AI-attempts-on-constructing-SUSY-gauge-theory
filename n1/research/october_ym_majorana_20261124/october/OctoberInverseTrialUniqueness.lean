-- SPDX-License-Identifier: Apache-2.0
import OctoberInverseTrialDistance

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

include Φ O

/-- The deviation from the imposed real coarse-coupling difference is exactly
    the accumulated difference of the retained scalar charges. -/
theorem transported_residual (i : Fin (N+1)) :
    ‖(p'.beta i-p.beta i)-(bonusB p'-bonusB p)‖ ≤
      (5/267:ℝ)*(brace A.B.a i/brace A.B.a 0)*‖bonusB p'-bonusB p‖ := by
  let u := weightA Φ O p p'
  let r := brace A.B.a i
  let δ := bonusB p'-bonusB p
  have charged : (p'.beta i-p.beta i)-δ = -∑ k∈prior N i,(p'.owed k-p.owed k) := by
    rw [strideB p p' i]; dsimp only [δ,bonusB]; ring
  have total : ∑ k∈prior N i, stow A.B.a v k ≤ glint*r := (vault Φ O p).accounts i
  have distance := track_sharp Φ O p p'
  change u ≤ (160/267:ℝ)*‖δ‖/brace A.B.a 0 at distance
  change ‖(p'.beta i-p.beta i)-δ‖ ≤ (5/267:ℝ)*(r/brace A.B.a 0)*‖δ‖
  rw [charged,norm_neg]
  calc
    _ ≤ ∑ k∈prior N i, ‖p'.owed k-p.owed k‖ := norm_sum_le ..
    _ ≤ ∑ k∈prior N i, stow A.B.a v k * (4*u) := by
      exact sum_le_sum fun k _ => (beauty Φ O p p' k).2.trans_eq (by dsimp only [u]; ring)
    _ = (∑ k∈prior N i, stow A.B.a v k)*(4*u) := (sum_mul ..).symm
    _ ≤ (glint*r)*(4*u) := mul_le_mul_of_nonneg_right total (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = (r/32)*u := by unfold glint; ring
    _ ≤ (r/32)*((160/267:ℝ)*‖δ‖/brace A.B.a 0) := mul_le_mul_of_nonneg_left distance
      (div_nonneg (braceP Φ i).le (by norm_num))
    _ = _ := by ring

/-- At a fixed target, the residual vanishes at the terminal level. The
    deterministic forward history then gives equality of every retained entry. -/
theorem one (h : bonusB p'=bonusB p) (m : ℕ) (hm : m≤N) : p'.trail m=p.trail m := by
  have terminal := transported_residual Φ O p p' (Fin.last N)
  rw [h,sub_self,norm_zero,mul_zero,sub_zero] at terminal
  have same : (p'.trail N).beta=(p.trail N).beta := sub_eq_zero.mp (norm_le_zero_iff.mp terminal)
  exact L.deterministic p'.rises p.rises same hm

example : @one = @YM.PhysicalNext.Repeat.Muse.Contest.one := rfl

end YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse
#print axioms YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.transported_residual
#print axioms YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.one
