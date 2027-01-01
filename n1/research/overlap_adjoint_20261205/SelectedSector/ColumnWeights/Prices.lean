import ColumnWeights.Counting

/-! The very same exponential envelope serves both marginal sums. Half of the original decay can still be kept inside the matrix norm. -/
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

open ActualStoredFaceSelectorPrice851 (anchor)
open PhysicalWindows (distance)
variable (odd : l = 2*(l/2)+1)

variable (atBase : Located a) (sq : Squares a M)

open PhysicalWindows (total total_nn volume)
open WindowJets (rowWeight)
variable (hρ : 0 < ρ) (ha : 0 ≤ A)

include odd atBase sq hρ ha in
theorem prices (live : Finset (Link (l*m))) :
    Prices (distance l m (center l)) (ρ/2) (a.atRow ∘ Subtype.val)
      (envelope l m a live ρ A) (A*total l (ρ/2)) (A*columnTotal H l (ρ/2)) := by
  have hp : 0 < ρ/2 := half_pos hρ
  refine ⟨fun _ _ => mul_nonneg ha (Real.exp_pos _).le,mul_nonneg ha (total_nn _ _),
    mul_nonneg ha (column_nn _ _ _),?_,?_⟩
  · intro r
    simp only [rowWeight,envelope,Function.comp_apply,mul_assoc,split_exp,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (volume _ hp _) ha
  intro z
  simp only [rowWeight,envelope,Function.comp_apply,mul_assoc,split_exp,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (column_volume odd atBase sq hp _ z) ha

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.prices
