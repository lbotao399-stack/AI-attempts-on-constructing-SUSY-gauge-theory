import TargetThinCollisions.Reduction

/-! A cutoff-independent packing bound. Above this order every tuple hits the prescribed neighborhood. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {d h a : ℝ}

theorem inject_tile {hd : 0 < d} {hh : 0 < h} {t : Fin j → Tile hd hh}
    (u : clear t) : Function.Injective t := by
  have a : ∀ i k, i < k → t i ≠ t k := by
    intro i k hik e
    have g := (mem_filter.mp (u i k hik)).2
    rw [e] at g
    apply g
    refine ⟨0,?_⟩
    simp only [sub_self, move_zero, norm_zero]
    positivity
  intro i k g
  by_contra f
  rcases lt_or_gt_of_ne f with b|b
  · exact a i k b g
  · exact a k i b g.symm

theorem packed (hd : 0 < d) (hh : 0 < h) (x : Fin j → Space)
    (u : (tiles hd hh).card < j) : collision d (13*h) x := by
  by_contra f
  have e := collar_off hd hh f
  have cl : ∀ t : Fin j → Tile hd hh, ¬ clear t := by
    intro t ht
    have a := Fintype.card_le_of_injective _ (inject_tile ht)
    exact Nat.not_le_of_gt u (by simpa only [Fintype.card_fin,Tile,Fintype.card_coe] using a)
  rw [TargetThinSinglets.collar,filter_true_of_mem (fun t _ => cl t),bump_unit] at e
  exact one_ne_zero e

def packing (hd : 0 < d) (hh : 0 < h) : ℕ :=
  (tiles hd (show 0 < h / 13 by positivity)).card

theorem packed_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ)
    (hd : 0 < d) (hh : 0 < h) (u : packing hd hh < j) :
    localWeight N β hc a d h j = (j.factorial : ℂ) * (nativePoly N β c true).coeff j := by
  rw [← total_weight β hc N j,localWeight]
  refine congrArg (fun s : Finset (Fin j → Slot N) => ∑ v ∈ s, weight β hc v)
    (filter_true_of_mem fun v _ => ?_)
  have b := packed hd (show 0 < h / 13 by positivity) (locations a (shape v)) u
  rwa [show 13 * (h / 13) = h by ring] at b

end
end TargetThinCollisions

#print axioms TargetThinCollisions.inject_tile
#print axioms TargetThinCollisions.packed
#print axioms TargetThinCollisions.packing
#print axioms TargetThinCollisions.packed_eq
