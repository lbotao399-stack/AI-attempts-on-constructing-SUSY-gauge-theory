import SourceWeights.Fine

/-! The same scalar path list supplies each real color entry. The geometry may enlarge a target set, while every surviving occurrence must be retained. -/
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

variable {paths : H → Plaquette (l*m) → Plaquette (l*m) → List (Lift (l*m))}

structure Ell (a : Geometry H l m S T J K I)
    (paths : H → Plaquette (l*m) → Plaquette (l*m) → List (Lift (l*m)))
    (cut : ℕ) (ρ Z : ℝ) : Prop where
  flat : ∀ i q, Row id (face a i q) (face a i) (paths i q) ρ Z
  keep : ∀ i q q', acts (paths i q q') cut → q' ∈ a.target i q

def ell (paths : H → Plaquette (l*m) → Plaquette (l*m) → List (Lift (l*m)))
    (cut : ℕ) (V : Config m) (i : H) (q : Plaquette (l*m)) (c : Fin 3)
    (q' : Plaquette (l*m)) (u : Fin 3) :=
  value (paths i q q') cut c u (copied l (center l) V)

variable (tr : Ell a paths cut ρ Z)

omit [Fintype S] [Fintype T] in
include tr in
theorem Ell.mask (i : H) (q q' : Plaquette (l*m)) (c u : Fin 3) (V : Config m) :
    (if q' ∈ a.target i q then ell paths cut V i q c q' u else 0) =
      ell paths cut V i q c q' u := by
  split
  · rfl
  next h => exact (absent (mt (tr.keep i q q') h) _ _ _).symm

include tr in
theorem Ell.agree [Fintype H]
    (G : H → Link m → Site (l*m) → SU2)
    (agree : d.ell = ell paths cut V) :
    (LocalRows.data a live G F C w d V).ell = ell paths cut V := by
  funext i q c q' u
  simp only [LocalRows.data,entries,agree]
  exact tr.mask i q q' c u V


end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Ell
#print axioms XuGap.SourceWeights.ell
#print axioms XuGap.SourceWeights.Ell.mask
#print axioms XuGap.SourceWeights.Ell.agree
