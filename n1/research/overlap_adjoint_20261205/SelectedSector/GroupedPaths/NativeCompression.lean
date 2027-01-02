import GroupedPaths.NativeRates

/-! Free convolution equations at all integer displacements give both true inverse errors of the color transfer. No curved inverse or rank equality is an input. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}
variable {I J K : Type} {X : I → Site n} {Y : J → Site n} {Z : K → Site n}
variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    {f g b : Type} [Fintype f] [Fintype g] [Fintype b] [DecidableEq f] [DecidableEq g] [DecidableEq b]
    {P : LiftTable α X X} {R A : LiftTable α Y X} {D : LiftTable α X Y}
    {E : LiftTable α Y Y} {t : ℝ} {V : Transfer Ω f g b}
    (l : (f ⊕ g) ≃ I × Fin 3) (m : b ≃ J × Fin 3)

structure FreeCompression (P : LiftTable α X X) (R A : LiftTable α Y X)
    (D : LiftTable α X Y) (E : LiftTable α Y Y) (t : ℝ) : Prop where
  id : E.isUnit
  proj : P.Rates t 2 3
  row : R.Rates t 2 3
  direct : A.Rates t 2 3
  solve : D.Rates t 5 7
  compress : R.product P A
  range : P.product D D
  right : A.product D E
  left : D.product A P

structure PairErrors (V : Transfer Ω f g b) (P : LiftTable α X X) (R : LiftTable α Y X)
    (U : Ω → Config n) (l : (f ⊕ g) ≃ I × Fin 3) (m : b ≃ J × Fin 3) (t δ : ℝ) : Prop where
  fine : ∀ u, V.P u * V.P u = V.P u
  coarse : ∀ u, V.H u * V.H u = V.H u
  graph : Admits α (fun u => V.B u - 1) δ
  proj : Admits α (fun u => V.projection u - P.native U l l u) (δ*t^4)
  row : Admits α (fun u => V.row u - R.native U m l u) (δ*t^4)

theorem FreeCompression.data (d : FreeCompression P R A D E t)
    (ha : 0 ≤ α) (ht : 1 ≤ t) (h : WeakChart U δ) (p : PairErrors V P R U l m t δ) :
    CompressionData α t δ V (P.native U l l) (R.native U m l) (A.native U m l)
      (D.native U l m) where
  fine := p.fine
  coarse := p.coarse
  graph := p.graph
  proj := ⟨d.proj.lift l l,p.proj⟩
  row := ⟨d.row.lift m l,p.row⟩
  product := d.compress.price h ha ht m l l d.row d.proj (by decide)
  lift := d.solve.lift l m
  rangeError := d.range.price h ha ht l l m d.proj d.solve (by decide)
  rightError := (d.right.reverse h ha ht m l m d.direct d.solve (show 3+7 ≤ 11 by decide)).congr
    (fun u => by rw [d.id.native])
  leftError := d.left.reverse h ha ht l m l d.solve d.direct (by decide)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.FreeCompression
#print axioms XuGap.GroupedPaths.PairErrors
#print axioms XuGap.GroupedPaths.FreeCompression.data
