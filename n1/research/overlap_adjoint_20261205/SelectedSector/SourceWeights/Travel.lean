import LocalRows.Physical

/-! Signed paths on the actual configuration. Positive-order derivative speeds add through the product in Hilbert operator norm, including repeated reads of the same link. -/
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

theorem orient (h : angular N x t D u) (b : Bool) :
    angular N x t D (fun y => AxialCopies.orient b (u y)) := by
  cases b
  · exact FrozenLog.inverse h
  exact h

include ht lt hd in
theorem path (h : ∀ e ∈ pathReads z p, angular N x t D (fun y => U y e)) :
    angular N x t (p.length*D) (fun y => travel (U y) z p) := by
  induction p generalizing z with
  | nil =>
    simp only [TreeSlice.empty,List.length_nil,Nat.cast_zero,zero_mul]
    exact FrozenLog.stationary _ _ _ ht
  | cons s p ih =>
    have a := orient (h (stepRead z s) (by simp [pathReads])) (PatchGap.letter z s).2
    have b := ih (z := stepEnd z s) (fun e he => h e (by simp [pathReads,he]))
    simp only [TreeSlice.cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm]
    exact FrozenLog.product a b lt hd (by positivity)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.orient
#print axioms XuGap.SourceWeights.path
