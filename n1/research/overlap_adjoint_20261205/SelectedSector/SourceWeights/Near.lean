import SourceWeights.Action

/-! An identically absent exterior contributes no derivative, including at order zero. The radius charge also treats the opposite orientation. -/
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

variable (row : Row loc y target K ρ R) (i : Fin 3) (j : I → Fin 3)
    {F : I → E → ℝ} {w : Site m}

include ht hd ha hρ in
theorem near (h : marked N x t D A f) (outside : ¬dist y w ≤ B → ∀ v, f v = 0) :
    marked N x t D (A * Real.exp (ρ*B) * Real.exp (-ρ*dist y w)) f := by
  by_cases e : dist y w ≤ B
  · refine h.expand ht hd le_rfl ?_
    rw [mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right ha (Real.one_le_exp (by
      linarith only [mul_le_mul_of_nonneg_left e hρ.le]))
  rw [show f = fun _ => 0 from funext (outside e)]
  exact WindowJets.fixed _ (by rw [norm_zero]; positivity) ht hd

include ht lt hd proj vel hρ hb ha row in
theorem Row.local_column
    (h : ∀ k, acts (K k) cut → marked N x t (B*tau P o (target k)) A (F k))
    (outside : ∀ k, acts (K k) cut → ¬dist (target k) w ≤ W → ∀ v, F k v = 0) :
    marked N x t ((rotation N*D+B)*tau P o y)
      (charge N P ρ * R * (A * Real.exp (ρ*W)) * Real.exp (-ρ*dist y w))
      (fun v => apply K cut i j (U v) (fun k => F k v)) :=
  Row.column ht lt hd proj vel hρ hb (mul_nonneg ha (Real.exp_pos _).le) row i j
    fun k e => near ht (mul_nonneg hb tau_nn) hρ ha (h k e) (outside k e)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.near
#print axioms XuGap.SourceWeights.Row.local_column
