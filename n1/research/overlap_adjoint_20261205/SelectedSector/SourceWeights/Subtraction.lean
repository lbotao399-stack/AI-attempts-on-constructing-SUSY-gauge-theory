import SourceWeights.Pull

/-! Both fine and noise subtractions have the full coupling factor from order zero. The comparison with (10.7) uses the unclipped branch with the recorded flags. -/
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

open ActualNativeCurvatureChord851 (chord)
open PatchGap (word projectionCost projection_nn)
variable {p₀ p₁ : Plaquette m} {path : List (Link m × Bool)}
    (orient : AxialCopies.traversal (oriented p₀) path)
    (nn : 0 ≤ δ) (small : δ ≤ k*t) (clear : anchor p₀.1 ∉ AxialCopies.bad V δ)

variable {σ β : ℝ} {O : Output m}
    (hδ : 0 < δ) (hσ : 0 < σ) (out : Proper O l ρ Z)

variable {start : Site (l*m)} {pull : Source m → List (Lift (l*m))}
    (odd : l = 2*(l/2)+1)
    (row : Row id start (fun p => AxialCopies.root l (O.base p.1)) pull ρ Z)

variable (safe : Safe V δ (cell l m (center l) start) (required l cut δ σ))
    (pay : Real.sqrt O.direct ≤ Z)

def pullRate (N P : ℕ) (W : ℝ) := rotation N*linkRate N W+primeRate N P W

def pullPrice (N P : ℕ) (ρ Z k : ℝ) := charge N P ρ * (3*Z) * energyPrice N P ρ Z k

include hw in
theorem pullRate_nn (N P : ℕ) : 0 ≤ pullRate N P W :=
  add_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) (linkRate_nn hw)) (primeRate_nn hw N P)

include hρ in
theorem pullPrice_nn (hz : 0 ≤ Z) (N P : ℕ) (k : ℝ) : 0 ≤ pullPrice N P ρ Z k :=
  mul_nonneg (mul_nonneg (charge_nn hρ N P) (by positivity)) (energyPrice_nn hz _ _ _ _)

include ht lt hw le nn small hρ out odd row safe pay in
theorem pull_jet (N : ℕ) (c : Fin 3) :
    priced N (0:E) (pullRate N P W*tau P o (cell l m (center l) start))
      (t*pullPrice N P ρ Z k)
      (fun v => block pull cut c (copied l (center l) (left L V t v))
        (O.energy cut (left L V t v))) := by
  rw [pullPrice,mul_left_comm t]
  refine Row.vector ht lt (linkRate_nn hw) (projection l m) (copies ht lt hw le l N V)
    hρ (primeRate_nn hw N P) (mul_nonneg ht (energyPrice_nn ((Real.sqrt_nonneg _).trans pay) _ _ _ _))
    row c (F := fun p j v => O.energy cut (left L V t v) p j) ?_
  rintro ⟨p,j⟩ e u
  rw [AxialCopies.root_cell odd]
  exact energy_jet ht lt hw le hρ nn small out (pull_clear odd row safe e).1 pay N j u

include hδ hσ out odd row safe in
theorem exact_pull (c : Fin 3) :
    block pull cut c (copied l (center l) V) (O.selected cut δ σ V) =
      block pull cut c (copied l (center l) V) (O.energy cut V) :=
  selected_pull hδ hσ out odd row safe V c

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.pullRate
#print axioms XuGap.SourceWeights.pullPrice
#print axioms XuGap.SourceWeights.pullRate_nn
#print axioms XuGap.SourceWeights.pullPrice_nn
#print axioms XuGap.SourceWeights.pull_jet
#print axioms XuGap.SourceWeights.exact_pull
