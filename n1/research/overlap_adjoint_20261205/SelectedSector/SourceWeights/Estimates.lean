import SourceWeights.Selected

/-! A single moving array for all three rows. The rates retain the weight at the oriented row endpoint. Each input column retains the distance to the positive coordinate, independently of the number of retained targets. -/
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

variable [Fintype H]

structure Estimates (N : ℕ) (a : Geometry H l m S T J K I) (live : Finset (Link (l*m)))
    (X : E → Data H (l*m) m) (P B₀ : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (t W D A B ρ Z k : ℝ) : Prop extends LocalRows.Bounds N a live X P o t D A B where
  decay : 0 < ρ
  velocity : 0 ≤ W
  constant : 1 ≤ Z
  weights : ∀ i, ∃ u v w : ℝ, ‖u‖ ≤ Z ∧ ‖v‖ ≤ Z ∧ ‖w‖ ≤ Z ∧
    ∀ y, (X y).channel i = u ∧ (X y).fine i = v ∧ (X y).noise i = w
  face_rows : ∀ i q j c, (i,Sum.inl (q,j,c)) ∈ parents live (potential a.read) →
    let w := tau P o (faceSite a i q)
    priced N (0:E) (pullRate N P W*w) (t*pullPrice N P ρ Z k) (fun v => (X v).v i q j c) ∧
    priced N (0:E) (transportRate N P W D*w) (charge N P ρ * (3*Z) * (t*B))
      (fun v => ∑ q', ∑ u, (X v).ell i q c q' u * (X v).k i q' u) ∧
    ∀ z : Coordinate (l*m), marked N (0:E) t (transportRate N P W D*w)
      (charge N P ρ * (3*Z) * (A * Real.exp (ρ*2)) *
        Real.exp (-ρ*dist (faceSite a i q) (cell l m (center l) z.1.1)))
      (fun v => ∑ q', ∑ u, (X v).ell i q c q' u * (X v).d i q' u z)
  noise_rows : ∀ i e c, (i,Sum.inr (e,c)) ∈ parents live (potential a.read) →
    priced N (0:E) (pullRate N P W*tau P o (bondSite a i e)) (t*pullPrice N P ρ Z k)
      (fun v => (X v).z i e c) ∧
    ∀ z : Coordinate (l*m), ¬dist (bondSite a i e) (cell l m (center l) z.1.1) ≤ (B₀:ℝ)+1 →
      ∀ v, (X v).Q i e c z = 0

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Estimates
