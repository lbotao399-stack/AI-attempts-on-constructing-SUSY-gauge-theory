import ResidualLaw.SeaPhysical
import PositiveHistory.SeaStage

/-! Identify the unrounded native heights in PositiveHistory with
the full Borel spectrum of the original regulator on its support. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

open ActualU1PolaritySpectralU01 ActualD01SpectralProjection ActualD01NativeInverse
variable (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0)

include h in
theorem sea_level_frame (t : ℝ) :
    atom U t = spec (energyFrame U) (atLevel (energyEigen U) t) := by
  apply (atom_fibre h t).unique
  rw [← singular_left h,← inverseEnergy,energy_spectral U]
  exact level_fibre (energyFrame_unitary_left U) (energyFrame_unitary_right U) _ _

include h in
theorem sea_same_projector (c : ℝ) : heightProjection U c = bAtom r U (c^2) := by
  rw [bAtom_eq r h,sea_level_frame r U h]
  simp only [heightProjection,energyMask,decide_eq_true_eq]
  rfl

include h in
theorem sea_distinct_values : heights r U = univ.image (energyEigen U) := by
  ext t
  rw [mem_heights,sea_level_frame r U h]
  constructor
  · rintro ⟨_,ne⟩
    by_contra p
    have z : atLevel (energyEigen U) t = 0 := by
      funext i
      exact if_neg (fun e => p (mem_image.mpr ⟨i,mem_univ _,e⟩))
    rw [z] at ne
    exact ne (map_zero (specLinear (energyFrame U)))
  · intro p
    obtain ⟨i,_,rfl⟩ := mem_image.mp p
    refine ⟨h,?_⟩
    intro e
    let V := energyFrame U
    have a := congrArg (fun X => star V * X * V) e
    simp only [V,spec,← mul_assoc,energyFrame_unitary_left U,one_mul,mul_zero,zero_mul] at a
    rw [mul_assoc,energyFrame_unitary_left U,mul_one] at a
    have b := congrArg (fun A => A i i) a
    simp [atLevel] at b

include h in
theorem sea_history_heights :
    PositiveHistory.heights U = (heights r U).image Real.sqrt := by
  rw [sea_distinct_values r U h,image_image]
  rfl

include h in
theorem sea_history_sum {E : Type} [AddCommMonoid E] (F : ℝ → E) :
    (∑ c ∈ PositiveHistory.heights U, F c) = ∑ t ∈ heights r U, F (Real.sqrt t) := by
  rw [sea_history_heights r U h]
  apply sum_image
  intro a ha b hb e
  have p := congrArg (fun x : ℝ => x^2) e
  exact (Real.sq_sqrt ((heights_resolve r h).1 a ha)).symm.trans
    (p.trans (Real.sq_sqrt ((heights_resolve r h).1 b hb)))

#print axioms XuGap.sea_level_frame
#print axioms XuGap.sea_same_projector
#print axioms XuGap.sea_distinct_values
#print axioms XuGap.sea_history_heights
#print axioms XuGap.sea_history_sum
end XuGap
