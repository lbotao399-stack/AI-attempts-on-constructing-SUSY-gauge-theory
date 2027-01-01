import TargetStressTransfer.MatrixTest

/-! The long-time conclusion in §2 of the January 1 argument from local field equations separately for each compact test and the two soft estimates on the original pair of insertions. The last version uses only diagonal readings. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι]

theorem from_fields (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (c : ∀ i, Recon.PointForm U κ (F i))
    {f : Fin 4 → ι → GoT.Test} (act : OnTests U φ f)
    {h : GoT.Test} (m : mass h = 1) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e)
    (lo : LowReading U (fun i => slice U (F i)) h A e)
    (soft : Tendsto (scaled (spectral U F) 5) (𝓝[>] 0) (𝓝 0)) :
    ∀ M, Short (spectral U F) (5+M) ∧ Long (height F) (5+M) := by
  obtain ⟨g,q,l,j⟩ := compact_action U sp heat a b act
  exact decay U sp heat a b c q l j m ha he lo soft

omit [CompleteSpace H] in
theorem diagonal_decay {F : ι → ℝ → Op} {err : ℝ → ℝ}
    (z : Tendsto err atTop (𝓝 0))
    (d : ∀ᶠ r : ℝ in atTop, ∀ i (v : H),
      ‖⟪F i r v,v⟫_ℂ‖ ≤ (err r / r^5) * ‖v‖^2) :
    Tendsto (fun r => height F r * r^5) atTop (𝓝 0) := by
  have q : Tendsto (fun r => 2*|err r|) atTop (𝓝 0) := by
    simpa using z.abs.const_mul 2
  refine squeeze_zero' ?_ ?_ q
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r p
    exact mul_nonneg (height_nonneg _ _) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),d] with r p s
  rw [← le_div_iff₀ (by positivity : 0 < r^5),mul_div_assoc]
  apply height_le
  intro i
  apply numerical_bound _ (by positivity)
  intro v
  exact (s i v).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))

theorem from_diagonals (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (c : ∀ i, Recon.PointForm U κ (F i))
    {f : Fin 4 → ι → GoT.Test} (act : OnTests U φ f)
    {h : GoT.Test} (m : mass h = 1) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e)
    (lo : Diagonal U φ h A e)
    {err : ℝ → ℝ} (z : Tendsto err atTop (𝓝 0))
    (d : ∀ᶠ r : ℝ in atTop, ∀ i (v : H),
      ‖⟪F i r v,v⟫_ℂ‖ ≤ (err r / r^5) * ‖v‖^2) :
    ∀ M, Short (spectral U F) (5+M) ∧ Long (height F) (5+M) :=
  from_fields U sp heat a b c act m (mul_nonneg (by norm_num) ha) he
    (low_diagonal U sp heat b ha lo)
    ((little_iff U sp heat c 5).mpr (diagonal_decay z d))

end
end TargetStressTransfer

#print axioms TargetStressTransfer.from_fields
#print axioms TargetStressTransfer.diagonal_decay
#print axioms TargetStressTransfer.from_diagonals
