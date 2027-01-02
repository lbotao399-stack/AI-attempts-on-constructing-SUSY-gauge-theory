import GroupedPaths.NativeCompression

/-! One lifted column and its two convolution tests. This uses the same projection and compressed row as both inverse tests. -/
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

structure FreeColumn (P : LiftTable α X X) (A : LiftTable α Y X)
    (Q : LiftTable α Y Z) (W : LiftTable α X Z) (t : ℝ) : Prop where
  rate : W.Rates t 5 7
  range : P.product W W
  solve : A.product W Q

variable {Q : LiftTable α Y Z} {W : LiftTable α X Z} {c : Type} [Fintype c]
    (r : c ≃ K × Fin 3) {T : Ω → Matrix b c ℂ}

omit [DecidableEq f] [DecidableEq g] [DecidableEq b] in
theorem FreeColumn.data (d : FreeCompression P R A D E t)
    (z : FreeColumn P A Q W t) (ha : 0 ≤ α) (ht : 1 ≤ t) (h : WeakChart U δ)
    (e : Admits α (fun u => T u - Q.native U m r u) (δ*t^4)) :
    ColumnData α t δ (P.native U l l) (A.native U m l) T (Q.native U m r)
      (W.native U l r) where
  actual := e
  lift := z.rate.lift l r
  rangeError := z.range.price h ha ht l l r d.proj z.rate (by decide)
  solveError := z.solve.reverse h ha ht m l r d.direct z.rate (by decide)

omit [DecidableEq f] [DecidableEq g] [Fintype I] [Fintype K] [Fintype f] [Fintype g] [Fintype c] in
theorem LiftTable.native_entry (i : f ⊕ g) (k : c) (u : Ω) :
    W.native U l r u i k =
      ∑' v, (W.get (l i).1 (r k).1).coeff v *
        actualRouteEntry (U u) (X (l i).1) (canonicalRoute v) (l i).2 (r k).2 := rfl

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.FreeColumn
#print axioms XuGap.GroupedPaths.FreeColumn.data
#print axioms XuGap.GroupedPaths.LiftTable.native_entry
