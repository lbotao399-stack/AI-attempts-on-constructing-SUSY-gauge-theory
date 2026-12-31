import WickJets.Evaluate
import WickJets.Lifted

/-! Equality of the actual lifted tables at every parameter, including each defect path. This identifies the whole varied table, beyond equality of its center. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
open scoped Matrix.Norms.L2Operator
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} [NeZero n] {u : E} {D α β δ : ℝ} {U : Ω → Config n}
variable {B : ℝ} (hd : 0 ≤ D) (le : D ≤ B) (paid : D ≤ B*δ)
    (V : Links U K u D) (weak : ∀ a, WeakChart (fun z => V.field z a) δ)
    (h : WeakChart U δ)
    {I J L : Type} {X : I → Site n} {Y : J → Site n} {Z : L → Site n}
    (F : LiftTable α X Y) (G : LiftTable α Y Z) (a : E)

theorem Walk.collect_eq {P Q : I → Entry Ω α} (T : ∀ i, Walk (P i) K u D)
    (b : Summable (fun i => (P i).total)) (c : Summable (fun i => (Q i).total))
    (v : ∀ i, (T i).evaluate a = Q i) :
    (Walk.collect T b).evaluate a = Entry.collect Q c := by
  have e : Q = (fun i => (T i).evaluate a) := (funext v).symm
  subst Q
  rfl

theorem Walks.evaluated {P Q : Paths Ω α I J} (T : Walks P K u D)
    (v : ∀ i j, (T i j).evaluate a = Q.get i j) : T.evaluate a = Q :=
  congrArg Paths.mk (funext fun i => funext fun j => v i j)

theorem Links.line_at (f : LiftKernel α) (x : Site n) (i j : Fin 3) :
    (V.line x f i j).evaluate a = f.line (fun z => V.field z a) x i j := rfl

theorem Links.defect_at (f g : LiftKernel α) (x : Site n) (i j : Fin 3) :
    (V.defect hd le paid weak h f g x i j).evaluate a =
      f.defect g (weak a) x i j := rfl

theorem Links.lines_at : (V.lines F).evaluate a = F.lines (fun z => V.field z a) := by
  exact congrArg Paths.mk (funext fun i => funext fun j =>
    V.line_at a (F.get i.1 j.1) (X i.1) i.2 j.2)

theorem Links.error_at [Fintype J] :
    (V.error hd le paid weak h F G).evaluate a = F.error G (weak a) := by
  exact Walks.evaluated a (V.error hd le paid weak h F G) (Q := F.error G (weak a))
    fun i k => Walk.collect_eq a
      (fun j => V.defect hd le paid weak h (F.get i.1 j) (G.get j k.1) (X i.1) i.2 k.2)
      (Q := fun j => (F.get i.1 j).defect (G.get j k.1) (weak a) (X i.1) i.2 k.2)
      (hasSum_fintype _).summable (hasSum_fintype _).summable
      (fun j => V.defect_at hd le paid weak h a (F.get i.1 j) (G.get j k.1) (X i.1) i.2 k.2)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walk.collect_eq
#print axioms XuGap.WickJets.Walks.evaluated
#print axioms XuGap.WickJets.Links.line_at
#print axioms XuGap.WickJets.Links.defect_at
#print axioms XuGap.WickJets.Links.lines_at
#print axioms XuGap.WickJets.Links.error_at
