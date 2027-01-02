import GroupedPaths.NativeColumn
import GroupedPaths.DirectEnds

/-! Fine and coarse end prices use the original scalar Fourier rows at the corresponding root, including the color multiplicity. Graph cancellation is imposed only on the free coefficients. -/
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

structure FreeEnds (P : LiftTable α X X) (WF : LiftTable α X Z) (WG : LiftTable α X T)
    (l : (f ⊕ g) ≃ I × Fin 3) (r : f ≃ K × Fin 3) (s : g ≃ M × Fin 3) (e a : ℝ) : Prop where
  particle : ∀ j, ∑ i, (WF.get (l (.inr i)).1 (r j).1).cost ≤ e
  particleRev : ∀ i, ∑ j, (WF.get (l (.inr i)).1 (r j).1).cost ≤ a
  hole : ∀ i, ∑ j, (WG.get (l (.inl i)).1 (s j).1).cost ≤ e
  holeRev : ∀ j, ∑ i, (WG.get (l (.inl i)).1 (s j).1).cost ≤ a
  cancel : ∀ i j v, (WG.get (l (.inr i)).1 (s j).1).coeff v =
    (P.get (l (.inr i)).1 (l (.inr j)).1).coeff v
  color : ∀ j, (s j).2 = (l (.inr j)).2

variable {l r s}
omit [DecidableEq f] [DecidableEq g] [Fintype I] [Fintype K] [Fintype M] in
theorem FreeEnds.particle_bound (k : FreeEnds P WF WG l r s e a) :
    Directional α (fun u => (WF.native U l r u).toRows₂) a e := by
  let B : Paths Ω α g f :=
    ⟨fun i j => (WF.lines U).get (l (.inr i)) (r j)⟩
  exact ⟨B,k.particleRev,k.particle,fun _ => rfl⟩

omit [DecidableEq f] [DecidableEq g] [Fintype I] [Fintype K] [Fintype M] in
theorem FreeEnds.hole_bound (k : FreeEnds P WF WG l r s e a) :
    Directional α (fun u => (WG.native U l s u).toRows₁) e a := by
  let B : Paths Ω α f g :=
    ⟨fun i j => (WG.lines U).get (l (.inl i)) (s j)⟩
  exact ⟨B,k.hole,k.holeRev,fun _ => rfl⟩

omit [DecidableEq f] [DecidableEq g] [Fintype I] [Fintype K] [Fintype M] in
theorem FreeEnds.graph (k : FreeEnds P WF WG l r s e a) (u : Ω) :
    (WG.native U l s u).toRows₂ = (P.native U l l u).toBlocks₂₂ := by
  ext i j
  change WG.native U l s u (.inr i) j = P.native U l l u (.inr i) (.inr j)
  rw [LiftTable.native_entry, LiftTable.native_entry]
  simp only [k.cancel, k.color]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.FreeEnds
#print axioms XuGap.GroupedPaths.FreeEnds.particle_bound
#print axioms XuGap.GroupedPaths.FreeEnds.hole_bound
#print axioms XuGap.GroupedPaths.FreeEnds.graph
