import SourceWeights.Color

/-! Source and column estimates for the signed block on a real fixed color vector at each target. -/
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
variable {a : Lift n} {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

variable {I : Type} [Fintype I] {target : I → Site m} {K : I → List (Lift n)}
    {R : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A)

variable {start : Site n} {stop : I → Site n} (row : Row id start stop K ρ R)
    (i : Fin 3) {F : I → Fin 3 → E → ℝ} {w : Site m}

include ht lt hd proj vel hρ hb ha row in
theorem Row.vector
    (h : ∀ k, acts (K k) cut → ∀ j, priced N x (B*tau P o (loc (stop k))) A (F k j)) :
    priced N x ((rotation N*D+B)*tau P o (loc start)) (charge N P ρ * (3*R) * A)
      (fun v => block K cut i (U v) (fun k j => F k j v)) := by
  simp only [← as_block]
  exact Row.source ht lt hd proj vel hρ hb ha (row.colors loc) i Prod.snd
    (F := fun k => F k.1 k.2) fun k e => h k.1 e k.2

include ht lt hd proj vel hρ hb ha row in
theorem Row.response
    (h : ∀ k, acts (K k) cut → ∀ j, marked N x t (B*tau P o (loc (stop k))) A (F k j))
    (outside : ∀ k, acts (K k) cut → ¬dist (loc (stop k)) w ≤ W → ∀ j v, F k j v = 0) :
    marked N x t ((rotation N*D+B)*tau P o (loc start))
      (charge N P ρ * (3*R) * (A * Real.exp (ρ*W)) * Real.exp (-ρ*dist (loc start) w))
      (fun v => block K cut i (U v) (fun k j => F k j v)) := by
  simp only [← as_block]
  exact Row.local_column ht lt hd proj vel hρ hb ha (row.colors loc) i Prod.snd
    (F := fun k => F k.1 k.2) (fun k e => h k.1 e k.2) fun k e d => outside k.1 e d k.2

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Row.vector
#print axioms XuGap.SourceWeights.Row.response
