import SourceWeights.Neighborhood

/-! The scalar path data of the fine and primed curvature kernels and the fine and noise parts of the same map in (10.7). Index the pullback by both coarse components before summation. -/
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

structure Kernels (H : Type) (l m : ℕ) where
  channel : H → ℝ
  direct : H → ℝ
  noise : H → ℝ
  fine : H → Plaquette (l*m) → Plaquette (l*m) → List (Lift (l*m))
  coarse : H → Output m
  v : H → Plaquette (l*m) → Fin 2 → Source m → List (Lift (l*m))
  z : H → Link m → Source m → List (Lift (l*m))

structure Costs (a : Geometry H l m S T J K I) (G : Kernels H l m)
    (cut : ℕ) (ρ Z : ℝ) : Prop where
  pos : 0 < ρ
  large : 1 ≤ Z
  fine : Ell a G.fine cut ρ Z
  prime : ∀ i, Proper (G.coarse i) l ρ Z
  fineMap : ∀ i q j, Row id (face a i q)
    (fun p => AxialCopies.root l ((G.coarse i).base p.1)) (G.v i q j) ρ Z
  noiseMap : ∀ i e, Row id (AxialCopies.root l (bondSite a i e))
    (fun p => AxialCopies.root l ((G.coarse i).base p.1)) (G.z i e) ρ Z
  channel : ∀ i, ‖G.channel i‖ ≤ Z
  direct : ∀ i, Real.sqrt (G.direct i) ≤ Z
  noise : ∀ i, Real.sqrt (G.noise i) ≤ Z
  output : ∀ i, Real.sqrt (G.coarse i).direct ≤ Z

variable (G : Kernels H l m)

def Kernels.terms (cut : ℕ) (V : Config m) (v' : H → Source m → Fin 3 → ℝ) : Terms H l m where
  channel := G.channel
  fine i := Real.sqrt (G.direct i)
  noise i := Real.sqrt (G.noise i)
  ell := ell G.fine cut V
  v i q j c := block (G.v i q j) cut c (copied l (center l) V) (v' i)
  z i e c := block (G.z i e) cut c (copied l (center l) V) (v' i)

def Kernels.good (cut : ℕ) (V : Config m) :=
  G.terms cut V (fun i => (G.coarse i).energy cut V)

def Kernels.actual (cut : ℕ) (δ σ : ℝ) (V : Config m) :=
  G.terms cut V (fun i => (G.coarse i).selected cut δ σ V)

def Kernels.fixed (cut : ℕ) (δ σ : ℝ) (V U : Config m) :=
  G.terms cut U (fun i p c => (G.coarse i).mask δ σ V p * (G.coarse i).energy cut U p c)

theorem Kernels.center (cut : ℕ) (δ σ : ℝ) (V : Config m) :
    G.fixed cut δ σ V V = G.actual cut δ σ V := rfl

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Kernels
#print axioms XuGap.SourceWeights.Costs
#print axioms XuGap.SourceWeights.Kernels.terms
#print axioms XuGap.SourceWeights.Kernels.good
#print axioms XuGap.SourceWeights.Kernels.actual
#print axioms XuGap.SourceWeights.Kernels.fixed
#print axioms XuGap.SourceWeights.Kernels.center
