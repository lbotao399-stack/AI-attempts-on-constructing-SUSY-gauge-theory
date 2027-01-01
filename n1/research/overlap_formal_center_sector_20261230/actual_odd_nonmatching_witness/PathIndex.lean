import PathBlock
import PencilUnitary
import ShiftDifference
import TwistLift

/-! The Wilson path uses the original mass, metric and chirality.
Only the signed trace is transported through the sheared interpolation. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem pencil_margin {I : Type} [Fintype I] [DecidableEq I] (W : WilsonFrame I)
    (b θ : ℝ) (hp : 0 < θ) (hu : b*θ ≤ 1/5) (B : Op I) (pos : 0 ≤ B)
    (sq : (1-b*θ) • (1:Op I) + θ • B ≤ W.H*W.H) :
    (4/5:ℝ) • (1:Op I) ≤ W.H*W.H :=
  le_trans (smul_le_smul_of_nonneg_right (by linarith : 4/5 ≤ 1-b*θ) zero_le_one)
    ((le_add_of_nonneg_right (smul_nonneg hp.le pos)).trans sq)

theorem reference_margin (hn : 20 ≤ N.val) :
    let W := firstLine N (pairedLabel .direct) 0
    (4/5:ℝ) • (1:Op (LineSite N)) ≤ W.H*W.H := by
  have m := pencil_margin _ (51/25) _ (angle_pos N) (by linarith [angle_small hn])
    _ (both_range _).1 (matching_square .direct 0 hn)
  rw [oriented,perm_hermitian] at m
  exact m

theorem undo_trace (W : WilsonFrame (LineSite N)) (hn : 20 ≤ N.val)
    (c : Commute (W.T 1) (W.T 2))
    (b : (4/5:ℝ) • (1:Op (LineSite N)) ≤ W.H*W.H)
    (X : Op (LineSite N)) (unit : X ∈ unitary _)
    (ch : W.chir * X = X * (firstLine N (pairedLabel .direct) 0).chir)
    (hop : (untwist W).H * X = X * (firstLine N (pairedLabel .direct) 0).H) :
    (W.chir * (1-W.overlap)).trace =
      lineTrace (N:=N) (angle (pairedLabel .direct) 0) (0,0) := by
  obtain ⟨mag,tr⟩ := pencil_unitary (untwist W) (firstLine N (pairedLabel .direct) 0)
    X unit hop ch (reference_margin hn)
  exact (pencil_frame (untwist W) W 1 rfl rfl mag b (undo_delta W c)).symm.trans tr

theorem index_from_matching (l : Label) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (tr : lineTrace (N:=N) (angle l 0) (0,0) =
      lineTrace (N:=N) (angle (pairedLabel .direct) 0) (0,0))
    (α : Axis → ℝ) : chargedIndex N l α = -1 := by
  rw [line_trace_index _ (magnetic_cap N l 0 hn),
    line_trace_index _ (magnetic_cap N _ 0 hn)] at tr
  have h : chargedIndex N l 0 = chargedIndex N (pairedLabel .direct) 0 :=
    Int.cast_injective (α:=ℂ) tr
  exact ((charged_holonomy l e hn α 0).trans h).trans
    (matching_counts .direct hn n even e 0).2.2.1

theorem path_margin (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    let W := firstLine N pathLabel α
    (4/5:ℝ) • (1:Op (LineSite N)) ≤ W.H*W.H :=
  pencil_margin _ (306/100) _ (angle_pos N) (by linarith [angle_small hn])
    _ (both_range _).1 (path_square hn α)

theorem path_index (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : chargedIndex N pathLabel α = -1 := by
  obtain ⟨X,unit,_,_,ch,hop⟩ := path_equiv N n even
  obtain ⟨_,_,_,_,c,_⟩ := path_weyl N 0
  exact index_from_matching pathLabel hn n even e
    (undo_trace (firstLine N pathLabel 0) hn c (path_margin hn 0) X unit ch hop) α

#print axioms pencil_margin
#print axioms reference_margin
#print axioms undo_trace
#print axioms index_from_matching
#print axioms path_margin
#print axioms path_index
end Actual1655.EvenFlux
