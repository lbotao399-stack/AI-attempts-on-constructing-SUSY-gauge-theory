-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonGerms

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Stationary YM.Wilson YM.Exterior YM.Bloch
open YM.Push.Uniform (firstClip wil initial_bounds)
open YM.Laurent Function
open scoped Topology

/-- The complex Hessian of every original Wilson top path with matching jets
    annihilates a site gradient in either entry, on each finite torus. -/
theorem finite_wilson_hessian_ward {G : Gauge} (hG : G.Simple) {n : Side}
    (p : Clip) (R : PathData G)
    (peak : ∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (energy ∘ represent))
    (μ : ℝ) (hm : 0 < μ)
    (x : Fin 2 → Phase (Lines G n 1)) (y : Phase (Lines G n 0)) (j : Fin 2) :
    noteAt (PoleTest (n:=n) p R μ) 2 (update x j (gradientA G n y)) = 0 := by
  let P := PoleTest (n:=n) firstClip (wil G) μ
  have jets := determinant_jets_of_peak p R peak μ hm
  have equal : noteAt (PoleTest (n:=n) p R μ) 2 = noteAt P 2 := by
    simp only [noteAt,beat,P,jets.jets 2 le_rfl]
  rw [equal]
  have bounds := initial_bounds G (p:=firstClip) (μ:=1) (C:=1) (Λ:=0)
    zero_lt_one zero_le_one le_rfl rfl
  have colored := pole_colored (n:=n) firstClip (wil G) μ bounds hm
  have reg : AnalyticAt ℝ P 0 := jets.right.analyticAt
  have hz : fderiv ℝ P 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply oneFlag hG (fderiv ℝ P 0) _ v
    intro u w
    rw [← tincture u]
    exact chain_fixed _ (colored u) reg.differentiableAt w
  apply note_kills P x y j (pole_green firstClip (wil G) μ bounds hm) reg
  intro i hi pos
  rw [show i=1 by omega]
  ext1 v
  simp [hz]

/-- Every site momentum has the exact forward-difference multiplier on either
    leg of the regulated Wilson Hessian, including the aliased frequencies. -/
theorem finite_wilson_plane_ward {G : Gauge} (hG : G.Simple) {n : Side}
    (p : Clip) (R : PathData G)
    (peak : ∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (energy ∘ represent))
    (μ : ℝ) (hm : 0 < μ) (q : Fin 2 → Site n) (i : Ink G 2)
    (d : YM.Stationary.Run 2) (j : Fin 2) :
    ∑ k : TypeFace 1, symbol 0 (mon (q j)) k vac *
      noteAt (PoleTest (n:=n) p R μ) 2 (glyph q i (update d j k)) = 0 := by
  have ward := finite_wilson_hessian_ward hG p R peak μ hm (glyph q i d) (relay (q j) (vac,i j)) j
  rw [gradient_wave,MultilinearMap.map_update_sum] at ward
  refine Eq.trans ?_ ward
  apply Finset.sum_congr rfl
  intro k _
  have changeLeg : glyph q i (update d j k) = update (glyph q i d) j (relay (q j) (k,i j)) := by
    funext l
    by_cases h : l=j <;> simp [h,glyph]
  rw [changeLeg]
  simp

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.finite_wilson_hessian_ward
#print axioms OctoberRecovery.Stationary.finite_wilson_plane_ward
