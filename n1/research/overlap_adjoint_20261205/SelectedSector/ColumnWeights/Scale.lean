import ColumnWeights.Costs

/-! Place every response at the oriented row and retain its distance to the input column. The minus sign on the noise tangent will be applied to its scalar multiplier. -/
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

variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    {i : H} {p : Plaquette (l*m)} {e : Link m} {c : Fin 3} {j : Fin 2}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)

variable {y z : Site m} {u v : ℝ} (hu : ‖u‖ ≤ Z) (hv : ‖v‖ ≤ Z)

include b hu in
theorem channel
    (p : marked N (0:E) t (α*tau P o y) (β*(A * Real.exp (ρ*γ)) *
      Real.exp (-ρ*SourceWeights.dist y z)) f)
    (lo : 0 ≤ α) (hi : α ≤ rate N P W D) (le : β ≤ factor N P ρ Z) (r : γ ≤ B₀+2) :
    marked N (0:E) t (rate N P W D*tau P o y)
      (response N P B₀ A ρ Z * Real.exp (-ρ*SourceWeights.dist y z)) (fun w => u * f w) := by
  have h := scalar b.pos.le hu p
  rw [← mul_assoc Z] at h
  refine relax b.pos.le h (mul_nonneg lo tau_nn) (mul_le_mul_of_nonneg_right hi tau_nn) ?_
  have a := zero_le_one.trans b.constant
  have e := zero_le_one.trans b.linear
  exact mul_le_mul_of_nonneg_left (mul_le_mul le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left r b.decay.le)) e)
    (mul_nonneg e (Real.exp_pos _).le) (factor_nn a _ _ _)) a

include b hu hv in
theorem direct
    (p : marked N (0:E) t (D*2^P*tau P o y) A f)
    (r : γ ≤ (B₀:ℝ)+2)
    (outside : ¬SourceWeights.dist y z ≤ γ → ∀ w, f w = 0) :
    marked N (0:E) t (rate N P W D*tau P o y)
      (response N P B₀ A ρ Z * Real.exp (-ρ*SourceWeights.dist y z))
      (fun w => u * (v * f w)) := by
  have d : 0 ≤ D*2^P := mul_nonneg b.rate (by positivity)
  have h := scalar b.pos.le hv (SourceWeights.near b.pos.le (mul_nonneg d tau_nn) b.decay
    (zero_le_one.trans b.linear) p outside)
  rw [← mul_assoc Z] at h
  exact channel b hu h d (direct_le b) (le_max_left _ _) r

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.channel
#print axioms XuGap.ColumnWeights.direct
