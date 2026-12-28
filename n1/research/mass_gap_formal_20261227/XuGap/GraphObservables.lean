import XuGap.GraphRows

/-!
# Entries of the closed graph projection lie in the generated bounded algebra
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Set
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : FieldGraph H)
variable {D : Submodule ℂ H} {d : Dense (D : Set H)}
    {M : Set (CoreField D)} {U : H →L[ℂ] H}


theorem FieldGraph.first_blocks (h : S.Stable U U) (k : S.Stable (adjoint U) (adjoint U))
    (x : H) :
    S.blockIn (U x) = U (S.blockIn x) ∧ S.blockOut (U x) = U (S.blockOut x) := by
  have a := congrArg (fun p : GraphSpace H => p.fst) (S.intertwine 1 h k (graphPair x 0))
  have b := congrArg (fun p : GraphSpace H => p.fst) (S.intertwine 1 h k (graphPair 0 x))
  change (S.proj 1 (graphPair (U x) (U 0))).fst = U (S.blockIn x) at a
  change (S.proj 1 (graphPair (U 0) (U x))).fst = U (S.blockOut x) at b
  rw [map_zero] at a b
  exact ⟨a,b⟩

theorem CoreField.observed_rows (d : Dense (D : Set H)) {A : CoreField D} (h : A ∈ M) :
    Observed d M (A.closure d).blockIn ∧ Observed d M (A.closure d).blockOut ∧
    Observed d M ((A.closure d).approx 1) ∧ Observed d M ((A.closure d).effect 1) := by
  let G := A.closure d
  exact ⟨fun _ e x => (G.first_blocks (e A h).1 (e A h).2 x).1,
    fun _ e x => (G.first_blocks (e A h).1 (e A h).2 x).2,
    fun _ e x => (G.local_blocks 1 (e A h).1 (e A h).2 x).2,
    fun _ e x => (G.local_blocks 1 (e A h).1 (e A h).2 x).1⟩

theorem graphComm_of_observed (h : ∀ X, Observed d M X → Commute U X) :
    GraphComm d M U := by
  have e (X : H →L[ℂ] H) (hx : Observed d M X) : Commute (adjoint U) X := by
    have ha := congrArg (ContinuousLinearMap.adjoint) (h _ hx.adjoint_closed).eq
    have m (X Y : H →L[ℂ] H) : adjoint (X*Y) = adjoint Y * adjoint X :=
      ContinuousLinearMap.adjoint_comp X Y
    rw [m,m,adjoint_adjoint] at ha
    exact ha.symm
  intro A ha
  obtain ⟨a,b,c,f⟩ := CoreField.observed_rows d ha
  exact ⟨(A.closure d).stable_of_rows U (h _ a) (h _ b) (h _ c) (h _ f),
    (A.closure d).stable_of_rows _ (e _ a) (e _ b) (e _ c) (e _ f)⟩

#print axioms XuGap.FieldGraph.first_blocks
#print axioms XuGap.CoreField.observed_rows
#print axioms XuGap.graphComm_of_observed

end XuGap
