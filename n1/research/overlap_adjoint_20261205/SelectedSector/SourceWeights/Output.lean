import SourceWeights.CoarseJet

/-! Equation (10.7) on one transformed coarse lattice. Compute the lifted truncation before the selector and before the map to the fine and noise entries. The hard decisions are held fixed for the extension. -/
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

structure Output (m : ℕ) where
  traversal : Plaquette m → List (Link m × Bool)
  prime : Plaquette m → Plaquette m → List (Lift m)
  direct : ℝ
  separation : Plaquette m → Plaquette m → ℝ

abbrev Source (m : ℕ) := Plaquette m × Fin 2

variable (g₀ : Output m)

def Output.base (p : Plaquette m) := corner p (g₀.traversal p)

def Output.curve (V : Config m) (p : Plaquette m) (c : Fin 3) :=
  coord c (word V (g₀.traversal p))

def Output.energy (cut : ℕ) (V : Config m) (p : Source m) (c : Fin 3) :=
  if p.2 = 0 then Real.sqrt g₀.direct * g₀.curve V p.1 c
  else block (g₀.prime p.1) cut c V (g₀.curve V)

def clamp (δ u : ℝ) := if u = 0 then 1 else min 1 (δ/u)

def Output.test (δ σ : ℝ) (V : Config m) (p : Plaquette m) :=
  ∀ p', radius V p' ≤ δ * Real.exp (g₀.separation p p' / σ)

def Output.mask (δ σ : ℝ) (V : Config m) (p : Source m) : ℝ := by
  classical
  exact if p.2 = 0 then clamp δ (radius V p.1)
    else if g₀.test δ σ V p.1 then 1 else 0

def Output.selected (cut : ℕ) (δ σ : ℝ) (V : Config m) (p : Source m) (c : Fin 3) :=
  g₀.mask δ σ V p * g₀.energy cut V p c

structure Proper (g : Output m) (l : ℕ) (ρ Z : ℝ) : Prop where
  loop : ∀ p, AxialCopies.traversal (oriented p) (g.traversal p)
  flat : ∀ p, Row id (g.base p) g.base (g.prime p) ρ Z
  lengths : ∀ p q, ∀ d ∈ g.prime p q, l*d.route.length ≤ d.length
  nonneg : ∀ p q, 0 ≤ g.separation p q
  places : ∀ p q, dist (g.base p) (g.base q) ≤ g.separation p q + 2

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Output
#print axioms XuGap.SourceWeights.Source
#print axioms XuGap.SourceWeights.Output.base
#print axioms XuGap.SourceWeights.Output.curve
#print axioms XuGap.SourceWeights.Output.energy
#print axioms XuGap.SourceWeights.clamp
#print axioms XuGap.SourceWeights.Output.test
#print axioms XuGap.SourceWeights.Output.mask
#print axioms XuGap.SourceWeights.Output.selected
#print axioms XuGap.SourceWeights.Proper
