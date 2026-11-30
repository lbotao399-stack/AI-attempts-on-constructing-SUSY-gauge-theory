-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Pick
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

/-- Both closed switching tests fit strictly inside the source kernel's
    original uniqueness domains at every patch size. -/
theorem exists_closed_kernel (G : Gauge) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : KernelChoices, C.penalty = κ ∧ C.frame_cut ≤ 1 / 1024 ∧
      C.predictor_cut ≤ 1 / 2048 ∧ (∀ P : Patch, P.Branches C G) ∧
      (∀ (P : Patch) (U : CoverConfig G),
        (∀ l k x y, G.chord (P.via (P.axial U (P.center,l)) U x y k) ≤ C.frame_cut) →
        ∃! h, P.minimizing U h) ∧
      (∀ (P : Patch) (Y : P.Connector G),
        P.bondCost Y (P.best Y) ≤ C.predictor_cut →
        ∃! u, ∀ v, P.bondCost Y u ≤ P.bondCost Y v) := by
  obtain ⟨D, hd, hD⟩ := YM.Axial.viable G κ hκ
  let C : KernelChoices := { D with
    frame_cut := min (D.frame_cut / 2) (1 / 1024)
    predictor_cut := min (D.predictor_cut / 2) (1 / 2048)
    frame_cut_pos := lt_min (half_pos D.frame_cut_pos) (by norm_num)
    predictor_cut_pos := lt_min (half_pos D.predictor_cut_pos) (by norm_num) }
  have hf (P : Patch) (U : CoverConfig G)
      (h : ∀ l k x y, G.chord (P.via (P.axial U (P.center,l)) U x y k) ≤ C.frame_cut) :
      ∃! b, P.minimizing U b := by
    apply (hD P).frame_unique
    exact fun l k x y => lt_of_le_of_lt (h l k x y) ((min_le_left _ _).trans_lt (half_lt_self D.frame_cut_pos))
  have hp (P : Patch) (Y : P.Connector G) (h : P.bondCost Y (P.best Y) ≤ C.predictor_cut) :
      ∃! u, ∀ v, P.bondCost Y u ≤ P.bondCost Y v := by
    apply (hD P).predictor_unique
    exact lt_of_le_of_lt h ((min_le_left _ _).trans_lt (half_lt_self D.predictor_cut_pos))
  refine ⟨C, hd, min_le_right _ _, min_le_right _ _, ?_, hf, hp⟩
  intro P
  constructor
  · exact fun U h => hf P U (fun l k x y => (h l k x y).le)
  · exact fun Y h => hp P Y (le_of_lt h)
  · exact (hD P).axial_exists

#print axioms exists_closed_kernel
end OctoberRecovery
