import SourceWeights.Travel

/-! Evaluate the adjoint matrix after completing the unitary product. A single smooth real polynomial on the fixed two-by-two matrix space handles the change of representation. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

def turn (M : Mat2) (i j : Fin 3) := coord i (M * colorBasis j * adj M)

theorem smooth_turn : ContDiff ℝ ∞ turn :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (coord i).contDiff.comp ((contDiff_id.mul (contDiff_const (c := colorBasis j))).mul adj.contDiff)

theorem turn_eq (g : SU2) (i j : Fin 3) : turn (fundamental g) i j = rot g i j := by
  change -(1/2:ℝ) * traceReal
    (colorBasis i * (fundamental g * colorBasis j * star (fundamental g))) = _
  simp only [rot,adjColor,mul_assoc]

def rotation (N : ℕ) := LocalRows.lift N 2 smooth_turn

theorem rotation_one (N : ℕ) : 1 ≤ rotation N := LocalRows.lift_one N 2 smooth_turn

include ht lt hd in
theorem entry (h : angular N x t D u) (i j : Fin 3) :
    WindowJets.marked N x t (rotation N*D) (rotation N) (fun y => rot (u y) i j) := by
  have v : Jet N x t D 2 (fun y => fundamental (u y)) :=
    ⟨by norm_num,LocalRows.unit _,FrozenLog.from_angular h⟩
  have a := v.post ht lt hd smooth_turn
  have b := a.contract (ContinuousLinearMap.proj i) (fun y => norm_le_pi_norm y i)
  have c := b.contract (ContinuousLinearMap.proj j) (fun y => norm_le_pi_norm y j)
  simp_rw [← turn_eq]
  exact LocalRows.marked ht lt hd c

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.turn
#print axioms XuGap.SourceWeights.smooth_turn
#print axioms XuGap.SourceWeights.turn_eq
#print axioms XuGap.SourceWeights.rotation
#print axioms XuGap.SourceWeights.rotation_one
#print axioms XuGap.SourceWeights.entry
