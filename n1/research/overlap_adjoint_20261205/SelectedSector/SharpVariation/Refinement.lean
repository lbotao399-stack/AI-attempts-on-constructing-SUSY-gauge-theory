import SpectralWindows.Limit

/-! Under refinement every coarser ordered component is the sum over the exact fibre of the finer assignment. Only labels on the actual finite spectrum matter. -/
namespace XuGap.SharpVariation
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (cell component)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι ξ : Type} [DecidableEq ι] [DecidableEq ξ] (κ : ℝ → ι) (τ : ℝ → ξ)
    (π : ι → ξ)
    (a : ∀ i, τ (ModeProduct.spectrum (overlap U) i) = π (κ (ModeProduct.spectrum (overlap U) i)))
local notation "d" => ModeProduct.spectrum (overlap U)

include a

theorem fibre (c : ξ) (j : ι) :
    cell U τ c * cell U κ j =
      (if π j = c then (1:ℂ) else 0) • cell U κ j := by
  by_cases y : π j = c
  · rw [if_pos y,one_smul,PairedCells.diagonal,PairedCells.diagonal,PowerTrace.mul]
    congr 1
    funext i
    by_cases h : κ (d i) = j <;> simp [a,h,y]
  rw [if_neg y,zero_smul,PairedCells.diagonal,PairedCells.diagonal,PowerTrace.mul]
  have e : (fun i => (if τ (d i) = c then (1:ℝ) else 0) *
      (if κ (d i) = j then 1 else 0)) = fun _ => 0 := by
    funext i
    by_cases h : κ (d i) = j <;> simp [a,h,y]
  rw [e]
  simp [PowerTrace.along]

variable {k : ℕ} (F : Fin k → Slot n → ℂ) (f : Fin k → ξ)

theorem restrict (j : Fin k → ι) :
    component U κ (fun i => F i ᵥ* cell U τ (f i)) j =
      if π ∘ j = f then component U κ F j else 0 := by
  let z := fun i => if π (j i) = f i then (1:ℂ) else 0
  have h : (∏ i, z i) = if π ∘ j = f then 1 else 0 := by
    split
    · next b =>
        exact Finset.prod_eq_one fun i _ => if_pos (congrFun b i)
    · next b =>
        obtain ⟨i,y⟩ := Function.ne_iff.mp b
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg y)
  have w := PairedCells.scale (orderedMatrix (majoranaMatrix U masslessTuning))
    (fun i l => (F i ᵥ* cell U κ (j i)) ((slotOrder n).symm l)) z
  rw [h] at w
  unfold component fieldWord
  simp only [vecMul_vecMul,fibre U κ τ π a,Matrix.vecMul_smul,Pi.smul_apply,smul_eq_mul]
  exact w.trans (by split <;> simp)

variable [Fintype ι]

theorem expansion :
    component U τ F f = ∑ j : Fin k → ι, if π ∘ j = f then component U κ F j else 0 := by
  unfold component
  rw [PairedCells.expansion U κ]
  exact Finset.sum_congr rfl (fun j _ => restrict U κ τ π a F f j)

end

/-! Passing to coarser cells can only decrease the absolute variation. A partition separating the distinct Gram eigenvalues dominates every finite choice of cells. -/
section
open Matrix MeasureTheory Filter ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (cell component)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι ξ : Type} [DecidableEq ι] [DecidableEq ξ] (κ : ℝ → ι) (τ : ℝ → ξ)
    (π : ι → ξ)
    (a : ∀ i, τ (ModeProduct.spectrum (overlap U) i) = π (κ (ModeProduct.spectrum (overlap U) i)))
local notation "d" => ModeProduct.spectrum (overlap U)

variable [Fintype ι] [Fintype ξ] {k : ℕ} (F : Fin k → Slot n → ℂ)

include a in
theorem monotone :
    (∑ f, ‖component U τ F f‖) ≤ ∑ j, ‖component U κ F j‖ := by
  simp only [fun f => expansion U κ τ π a F f]
  refine (Finset.sum_le_sum (fun f _ => norm_sum_le _ _)).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem (π ∘ j) (Finset.mem_univ _) (fun i _ y => by
    rw [if_neg (Ne.symm y),norm_zero]),if_pos rfl]

def separates : Prop := ∀ i j, κ (d i) = κ (d j) → d i = d j

theorem dominates (h : separates U κ) :
    (∑ f, ‖component U τ F f‖) ≤ ∑ j, ‖component U κ F j‖ := by
  classical
  let π : ι → ξ := fun i => if e : ∃ l, κ (d l) = i then τ (d e.choose) else τ 0
  refine monotone U κ τ π (fun i => ?_) F
  have a : ∃ l, κ (d l) = κ (d i) := ⟨i,rfl⟩
  simp only [π,dif_pos a,h _ _ a.choose_spec]

theorem gauge (h : separates U κ) (β : ℝ) (G : Config n → Fin k → Slot n → ℂ) :
    CellMeasure.variation β U τ G ≤ CellMeasure.variation β U κ G := by
  rw [CellMeasure.factor,CellMeasure.factor]
  exact mul_le_mul_of_nonneg_left (dominates U κ τ _ h)
    (ActualU2GaugeMass.gauge_density_nonnegative β U)

end

end
end XuGap.SharpVariation
#print axioms XuGap.SharpVariation.fibre
#print axioms XuGap.SharpVariation.restrict
#print axioms XuGap.SharpVariation.expansion
#print axioms XuGap.SharpVariation.monotone
#print axioms XuGap.SharpVariation.separates
#print axioms XuGap.SharpVariation.dominates
#print axioms XuGap.SharpVariation.gauge
