import PatchGap.WeakBond

/-! On each rooted patch choose a single minimizing frame from the actual pair matrix. All incident bonds using that patch can share this choice. The connector then minimizes its own loss. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open Filter Topology
open scoped Matrix.Norms.Operator
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

def minimizer (r : S) (M : PatchGap.Pairs S) := (PatchGap.rooted_min r M).choose

theorem minimize (M : Mat2) : ∃ q, ∀ g, PatchGap.loss M q ≤ PatchGap.loss M g := by
  have h : Continuous (PatchGap.loss M) :=
    continuous_const.sub (PatchGap.scalar.continuous.comp (continuous_const.mul
      (PatchGap.adj.continuous.comp HeldChart.continuous_input)))
  obtain ⟨q,_,e⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuousOn
  exact ⟨q,fun g => e (Set.mem_univ g)⟩

variable (p : PatchGap.Predictor n S T J K I) (V : Config n)

def predict (V : Config n) : SU2 :=
  (minimize (p.matrix V (minimizer p.b.r (p.l.inputs V))
    (minimizer p.b.s (p.r.inputs V)))).choose

theorem predicts : p.chosen V (predict p V) := by
  have h := (PatchGap.rooted_min p.b.r (p.l.inputs V)).choose_spec
  have k := (PatchGap.rooted_min p.b.s (p.r.inputs V)).choose_spec
  exact ⟨_,_,h.1,k.1,h.2,k.2,(minimize _).choose_spec⟩

theorem minimizing : p.branch V (predict p) :=
  fun _ => Eventually.of_forall fun _ => predicts _ _

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.minimizer
#print axioms XuGap.AxialCopies.minimize
#print axioms XuGap.AxialCopies.predict
#print axioms XuGap.AxialCopies.predicts
#print axioms XuGap.AxialCopies.minimizing
