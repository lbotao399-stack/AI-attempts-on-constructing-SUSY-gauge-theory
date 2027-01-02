import GroupedPaths.NativeEnds

/-! Direct compressed inverse and both dressed physical ends from the free scalar tables and literal weak comparisons. The actual color product defects and both curved Gram rank conditions have been removed as premises. -/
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
variable {M : Type} [Fintype M] {T : M → Site n}
    {QF : LiftTable α Y Z} {QG : LiftTable α Y T}
    {WF : LiftTable α X Z} {WG : LiftTable α X T}
    (r : f ≃ K × Fin 3) (s : g ≃ M × Fin 3) {e a : ℝ}

theorem native_transfer (ha : 0 ≤ α) (ht : SmallChart t δ) (h : WeakChart U δ)
    (d : FreeCompression P R A D E t) (p : PairErrors V P R U l m t δ)
    (wf : FreeColumn P A QF WF t) (wg : FreeColumn P A QG WG t)
    (ef : Admits α (fun u => V.AF u - QF.native U m r u) (δ*t^4))
    (eg : Admits α (fun u => V.AG u - QG.native U m s u) (δ*t^4))
    (ends : FreeEnds P WF WG l r s e a) :
    ∃ C, Resolves V.projection V.compressed C ∧ Admits α C (4*t^5) ∧ EndBounds α t δ e a V C :=
  (d.data l m ha ht.one h p).end_bounds ht ha
    (wf.data l m r d ha ht.one h ef) (wg.data l m s d ha ht.one h eg)
    ends.particle_bound ends.hole_bound ends.graph

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.native_transfer
