import SharpVariation.Limit

/-! Recover each distinct Gram eigenvalue as a ratio of two traces when the labelling separates the spectrum. A label with empty support returns zero. -/
namespace XuGap.HeightLabels
noncomputable section
open scoped BigOperators

section
open Matrix MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (component cell)
open SharpVariation (separates mesh)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (h : separates U κ)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "L" => star (overlap U) * overlap U

def eigenvalue (c : ι) :=
  (trace (cell U κ c * L)).re / (trace (cell U κ c)).re

def height (c : ι) := Real.sqrt (eigenvalue U κ c)

theorem empty (c : ι) (u : ¬∃ i, κ (d i) = c) : cell U κ c = 0 := by
  have a : (fun i => if κ (d i) = c then (1:ℝ) else 0) = fun _ => 0 := by
    funext i
    exact if_neg fun e => u ⟨i,e⟩
  rw [PairedCells.diagonal,a]
  simp [PowerTrace.along]

theorem positive (i : Slot n) : 0 < (trace (cell U κ (κ (d i)))).re := by
  rw [PairedCells.diagonal,PowerTrace.trace_along]
  exact Finset.sum_pos' (fun l _ => by split <;> norm_num)
    ⟨i,Finset.mem_univ _,by simp⟩

include h

theorem exact_value (i : Slot n) : eigenvalue U κ (κ (d i)) = d i := by
  rw [eigenvalue,div_eq_iff (positive U κ i).ne',PairedCells.diagonal,
    ModeProduct.diagonalize,PowerTrace.mul,PowerTrace.trace_along,PowerTrace.trace_along,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases e : κ (d l) = κ (d i)
  · rw [if_pos e,one_mul,mul_one,h _ _ e]
  rw [if_neg e,zero_mul,mul_zero]

theorem exact_height (i : Slot n) : height U κ (κ (d i)) = Real.sqrt (d i) := by
  rw [height,exact_value U κ h]

theorem value (c : ι) (i : Slot n) (u : κ (d i) = c) :
    height U κ c = Real.sqrt (d i) := u ▸ exact_height U κ h i

end

/-! A nonzero ordered component has no empty label, including at massless singular fields. Each used height therefore has an actual spectral witness. -/
section
open Matrix MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open PairedCells (component cell)
open SharpVariation (separates mesh)
variable {n : ℕ} [NeZero n] (U : Config n)
    {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
    (h : separates U κ)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "L" => star (overlap U) * overlap U
variable {k : ℕ} (F : Fin k → Slot n → ℂ) (f : Fin k → ι)
local notation "W" => component U κ F f

theorem zero (i : Fin k) (e : cell U κ (f i) = 0) : W = 0 := by
  let z : Fin k → ℂ := fun j => if j=i then 0 else 1
  let v := fun j l => (F j ᵥ* cell U κ (f j)) ((slotOrder n).symm l)
  have a := PairedCells.scale (orderedMatrix (majoranaMatrix U masslessTuning)) v z
  have w : (fun j l => z j * v j l) = v := by
    funext j l
    by_cases h : j=i
    · subst j; simp [v,e]
    simp [z,h]
  rw [w,Finset.prod_eq_zero (Finset.mem_univ i) (show z i = 0 from if_pos rfl),zero_mul] at a
  exact a

theorem support (u : W ≠ 0) (i : Fin k) : ∃ j, κ (d j) = f i := by
  by_contra e
  exact u (zero U κ F f i (empty U κ _ e))

variable {ξ : Type} [DecidableEq ξ] (τ : ℝ → ξ) (b : separates U τ)

include h b in
theorem identical (i : Slot n) : cell U κ (κ (d i)) = cell U τ (τ (d i)) := by
  rw [PairedCells.diagonal,PairedCells.diagonal]
  congr 1
  funext j
  by_cases y : d j = d i
  · simp [y]
  rw [if_neg (fun a => y (h j i a)),if_neg (fun a => y (b j i a))]

omit [DecidableEq ξ] in
def rename : Fin k → ξ := τ ∘ eigenvalue U κ ∘ f

include h b in
theorem transport (u : W ≠ 0) :
    eigenvalue U τ ∘ rename U κ f τ = eigenvalue U κ ∘ f ∧
      component U τ F (rename U κ f τ) = W ∧
        rename U τ (rename U κ f τ) κ = f := by
  have a (i : Fin k) : ∃ j, κ (d j) = f i ∧ τ (d j) = rename U κ f τ i := by
    obtain ⟨j,e⟩ := support U κ F f u i
    exact ⟨j,e,by simp only [rename,Function.comp_apply,← e,exact_value U κ h]⟩
  refine ⟨?_,?_,?_⟩
  · funext i
    obtain ⟨j,e,v⟩ := a i
    rw [Function.comp_apply,Function.comp_apply,← e,← v,exact_value U κ h,exact_value U τ b]
  · unfold component
    congr 1
    funext i
    obtain ⟨j,e,v⟩ := a i
    rw [← e,← v,identical U κ h τ b j]
  funext i
  obtain ⟨j,e,v⟩ := a i
  change κ (eigenvalue U τ (rename U κ f τ i)) = f i
  rw [← v,exact_value U τ b,e]

end

end
end XuGap.HeightLabels
#print axioms XuGap.HeightLabels.eigenvalue
#print axioms XuGap.HeightLabels.height
#print axioms XuGap.HeightLabels.empty
#print axioms XuGap.HeightLabels.positive
#print axioms XuGap.HeightLabels.exact_value
#print axioms XuGap.HeightLabels.exact_height
#print axioms XuGap.HeightLabels.value
#print axioms XuGap.HeightLabels.zero
#print axioms XuGap.HeightLabels.support
#print axioms XuGap.HeightLabels.identical
#print axioms XuGap.HeightLabels.rename
#print axioms XuGap.HeightLabels.transport
