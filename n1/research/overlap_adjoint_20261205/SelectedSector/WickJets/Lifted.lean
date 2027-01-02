import WickJets.Area
import WickJets.Arbitrary
import GroupedPaths.LiftTable

/-! Both lifted tables use one field and the original labels, including every intermediate site, spin and pair of windings. -/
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

def Links.defect (F G : LiftKernel α) (x : Site n) (i j : Fin 3) :
    Walk (F.defect G h x i j) K u B where
  value z p t := actualProductDefect (V.field z t) x p.1 p.2 (F.coeff p.1) (G.coeff p.2) i j
  original z p := by rw [V.center]; rfl
  measured p a := V.difference_measurable a x _ _ _ _ _ _
  bound z p a := V.curvature hd le paid weak z a x _ _ _ _ _ _

variable {I J L : Type} {X : I → Site n} {Y : J → Site n} {Z : L → Site n}
    (F : LiftTable α X Y) (G : LiftTable α Y Z)

def Links.lines : Walks (F.lines U) K u D :=
  fun i j => V.line (X i.1) (F.get i.1 j.1) i.2 j.2

def Links.error [Fintype J] : Walks (F.error G h) K u B :=
  fun i k => Walk.collect
    (fun j => V.defect hd le paid weak h (F.get i.1 j) (G.get j k.1) (X i.1) i.2 k.2)
    (hasSum_fintype _).summable

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Links.defect
#print axioms XuGap.WickJets.Links.lines
#print axioms XuGap.WickJets.Links.error
