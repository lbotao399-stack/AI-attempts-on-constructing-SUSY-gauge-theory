import SignedRows.PhysicalLayers
import SignedRows.ClassFamily
import SignedRows.MeasuredClasses

/-! The dependent sum of all class terms recovers the original physical output at the same field. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths OriginalActualThreeListArgumentMatrices948
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [Fintype J]
  {α e r b rp rm sj p s h q : ℝ}
  {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
  {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ}
variable [LinearOrder (SignedSlot G)]
  {I : Type} {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots F)
  {a : Ω → I → ℂ} {B₀ : ℝ}

variable (D : physicalLayers α s q V C Pplus J₀ Pminus P₁)
    (ha : 0 ≤ α) (hh : 0 < h)
    (price : ∀ x (v : Finset I), ∑ i ∈ v, ‖a x i‖ *
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+q^2)*(1+h*s)) / h)^(n i) ≤ B₀)

include ha hh price in
theorem physicalLayers.total (x : Ω) (y : Finset (SignedSlot G)) :
    HasSum (fun u => classTerm D.opened D.paired key h a u y x)
      (V.family C Pplus J₀ Pminus P₁ key h a x y) := by
  let f := fun u => classTerm D.opened D.paired key h a u y x
  have bound (v : Finset (Σ i, Fin (n i) → ℕ)) : ∑ u ∈ v, ‖f u‖ ≤ B₀ :=
    (Finset.sum_le_sum (fun u _ => Finset.single_le_sum
      (f := fun z => ‖classTerm D.opened D.paired key h a u z x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ y))).trans (classes_plain _ _ _ ha D.sq hh D.op price x v)
  have sm : Summable f :=
    (summable_of_sum_le (fun _ => norm_nonneg _) bound).of_norm
  have exact_word (i : I) : HasSum (fun τ => f ⟨i,τ⟩)
      (a x i * V.word C Pplus J₀ Pminus P₁ (key i) h x y) :=
    (D.word ha hh (key i) x y).mul_left (a x i)
  have eq := (sm.hasSum.sigma exact_word).tsum_eq
  unfold Transfer.family
  rw [eq]
  exact sm.hasSum

variable [MeasurableSpace Ω]

include ha in
theorem physicalLayers.measurable (op : pathMeasurable D.opened) (pr : pathMeasurable D.paired)
    (ma : ∀ i, Measurable (fun x => a x i)) (u : Σ i, Fin (n i) → ℕ)
    (y : Finset (SignedSlot G)) :
    Measurable (classTerm D.opened D.paired key h a u y) := by
  have t := measured_table (restrictOpen D.opened (key u.1)) (restrictPair D.paired (key u.1)) ha
    (fun i j => op (key u.1 i) j) (fun i j => pr (key u.1 i) (key u.1 j)) u.2 y
  unfold classTerm wordLayer scaledLayer
  exact (ma u.1).mul ((t.const_mul _).div_const _)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.physicalLayers.total
#print axioms XuGap.SignedRows.physicalLayers.measurable
