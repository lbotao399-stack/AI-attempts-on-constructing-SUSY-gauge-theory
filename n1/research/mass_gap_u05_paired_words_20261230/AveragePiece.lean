import PairedWords.CellSteps

/-! The deviation of an averaged scalar on each piece is the mean of the deviations. The exact ordered one-point terms cancel. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}

theorem average_piece (hc : CellAverage D z i N V R)
    (hd : 0 < δ) (hr : 0 < R) (hN : ‖delta tr μ N‖ ≤ min δ R / 4)
    (hf : tsupport f ⊆ band tr i μ δ ∩ room tr i μ R s)
    {C : ℝ} (hb : ∀ v : E4, inward s R v → ‖deviation D i N μ V (shiftT v f)‖ ≤ C) :
    ‖deviation (resetScalar D z) i N μ V f‖ ≤ C := by
  obtain ⟨m,hm,hR,hc⟩ := hc
  haveI : NeZero m := ⟨hm.ne'⟩
  let t := offsetVec tr N s (m := m)
  let G := shiftT (delta tr μ N) f
  have hG : InBox tr i G :=
    in_shifted_box hd (hN.trans (by gcongr; exact min_le_left _ _)) (hf.trans Set.inter_subset_left)
  have ht (j : Ranges m) : InBox tr i (shiftT (t j) G) := by
    rw [show G = shiftT (delta tr μ N) f from rfl,shift_comm]
    exact in_shifted_box (lt_min hd hr) hN (step_inside hf (step_size hR s j))
  have he : deviation (resetScalar D z) i N μ V f =
      cellMean (fun j : Ranges m => deviation D i N μ V (shiftT (t j) f)) := by
    change meanO D.R i N V G - z i N V G = _
    rw [hc s G hG ht]
    have hh (j : Ranges m) : deviation D i N μ V (shiftT (t j) f) =
        meanO D.R i N V G - D.z i N V (shiftT (t j) G) := by
      rw [deviation,shift_comm]
      exact congrArg (fun y => y - D.z i N V (shiftT (t j) G))
        (move_mean D.R i N (steps s j) V hG (ht j))
    simp only [hh,mean_sub,cell_const]
    rfl
  rw [he]
  exact mean_le (fun j => hb _ (step_size hR s j))

#print axioms PairedWords.average_piece

end PairedWords
end
