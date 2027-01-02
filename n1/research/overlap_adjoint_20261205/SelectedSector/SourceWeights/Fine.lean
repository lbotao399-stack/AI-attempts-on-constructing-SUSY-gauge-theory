import SourceWeights.Bases

/-! The source and derivative use the target's own oriented base. A derivative outside the two-unit support is identically zero. -/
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

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

variable [Fintype H] (bnd : LocalRows.Bounds N a live X P o t D A B)
    (sq : Squares a M)
    (take : (i,Sum.inl (q,j,c)) ∈ parents live (potential a.read))
    (target : q' = q ∨ q' ∈ a.target i q)

include bnd sq take target in
theorem target_source (u : Fin 3) :
    priced N (0:E) (D*2^P*tau P o (faceSite a i q')) (t*B)
      (fun v => (X v).k i q' u) :=
  unit_source bnd.rate (face_shift sq i q') (bnd.square i q j c take q' target u).1

include bnd sq take target in
theorem target_linear (u : Fin 3) (z : Coordinate (l*m)) :
    marked N (0:E) t (D*2^P*tau P o (faceSite a i q')) A
      (fun v => (X v).d i q' u z) :=
  unit_linear bnd.pos.le bnd.rate (face_shift sq i q') ((bnd.square i q j c take q' target u).2 z)

include bnd sq in
theorem target_zero (z : Coordinate (l*m))
    (outside : ¬dist (faceSite a i q') (cell l m (center l) z.1.1) ≤ 2)
    (u : Fin 3) (v : E) :
    (X v).d i q' u z = 0 := by
  refine (bnd.support v).fine i q' u z (fun h => outside ?_)
  have e := (OccupiedCover.distance_add _ _ _).trans
    (Nat.add_le_add (face_shift sq i q') (AxialCopies.square_range sq h))
  unfold dist
  exact_mod_cast e

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.target_source
#print axioms XuGap.SourceWeights.target_linear
#print axioms XuGap.SourceWeights.target_zero
