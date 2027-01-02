import ColumnWeights.Frozen

/-! The original held row equals the raw source plus the sum over the actual frozen links and all their colors. Projection remains confined to the active arguments. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates charge pullPrice pullRate transportRate faceSite bondSite)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k α β γ : ℝ} {f g : E → ℝ}

open Sprint19 (Rows Windows)
open PhysicalWindows (distance activeSet)
open SourceWeights (shiftCost moment)
variable {F : Type} [Fintype F] {o : ActualNativeFaceSelectorBall851.Site m} {x : E}
    {V : E → Rows (Coordinate (l*m)) F} {a : F → Coordinate (l*m)}
    {J : F → Coordinate (l*m) → ℝ} {T R C : ℝ}

open WindowJets (rowWeight)
variable (q : Weighted N P o x t D V a J T)
    (prices : Prices (distance l m (center l)) ρ a J R C) (hρ : 0 < ρ)

variable {fixed : Finset (Link (l*m))} {offset : E → Coordinate (l*m) → ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ B)
    (v : ∀ z ∈ activeSet fixed, priced N x (α*tau P o (project z)) (t*B) (fun w => offset w z))

include q prices hρ ha hb v in
theorem Weighted.hold :
    Weighted N P o x t (D+α) (fun y => held fixed (offset y) (V y)) a J
      (T+R*(moment ρ (P*N)*B)) := by
  have e (r : F) : D*tau P o (project (a r)) ≤ (D+α)*tau P o (project (a r)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) tau_nn
  refine ⟨q.pos,q.small,add_nonneg q.rate ha,
    add_nonneg q.cost (mul_nonneg prices.hr (mul_nonneg (SourceWeights.moment_nn hρ _) hb)),?_,?_⟩
  · intro r z
    exact (q.linear r z).expand q.pos.le (mul_nonneg q.rate tau_nn) (e r) le_rfl
  intro r
  rw [mul_add]
  exact KernelJets.sum_two (widen q.pos.le (q.source r) (mul_nonneg q.rate tau_nn) (e r) le_rfl)
    (frozen_sum q prices hρ ha hb v r)

omit [NeZero l] [NeZero m] in
theorem held_selection {live : Finset (Link (l*m))} {F : Type} [Fintype F]
    (read : F → Finset (Link (l*m))) (X : Rows (Coordinate (l*m)) F)
    (fixed : Finset (Link (l*m))) (u : Coordinate (l*m) → ℝ) :
    held fixed u (keep live read X) = keep live read (held fixed u X) := rfl

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Weighted.hold
#print axioms XuGap.ColumnWeights.held_selection
