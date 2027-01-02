import RetainedPaths.Items
import SignedRows.PhysicalLayers

/-! Sum the retained tables into the original occupied transfer with the same occupied inverse and the same input order. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths OriginalActualThreeListArgumentMatrices948
variable {Ω F G J I : Type} [Fintype F] [DecidableEq F] [Fintype G] [Fintype J]
    [LinearOrder (SignedSlot G)] {α s q h χ B R B₀ : ℝ}
    {V : Transfer Ω F G J} {D : Ω → Matrix (F ⊕ G) J ℂ}
    {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots F) (k : ℕ)
    (L : physicalLayers α (s/R^3) q V D Pplus J₀ Pminus P₁)
variable (ha : 0 ≤ α) (hc : 0 ≤ χ) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ B) (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (p : L.paired.cap (B*R^2))
variable {a : Ω → I → ℂ}
    (pay : ∀ x (v : Finset I), ∑ i ∈ v, ‖a x i‖ * (widthCost s q χ B / R^3)^(n i) ≤ B₀)

include ha hc pr cap hs hb cut p pay in
theorem original_table (x : Ω) (y : Finset (SignedSlot G)) :
    HasSum (fun u : indices L.opened L.paired key k h χ => item L.opened L.paired key k a u y x)
      (V.family D Pplus J₀ Pminus P₁ key h a x y) := by
  let f := fun u : indices L.opened L.paired key k h χ => item L.opened L.paired key k a u y x
  have bound (v : Finset (indices L.opened L.paired key k h χ)) : ∑ u ∈ v, ‖f u‖ ≤ B₀ :=
    (Finset.sum_le_sum (fun u _ => Finset.single_le_sum
      (f := fun z => ‖item L.opened L.paired key k a u z x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ y))).trans
      (items_plain _ _ _ _ ha hc pr cap hs hb cut L.op p L.sq pay x v)
  have sm : Summable f :=
    (summable_of_sum_le (fun _ => norm_nonneg _) bound).of_norm
  have hh := (pow_pos pr 3).trans_le cap
  have eq (i : I) : HasSum (fun τ => f ⟨i,τ⟩)
      (a x i * V.word D Pplus J₀ Pminus P₁ (key i) h x y) := by
    rw [Transfer.word, ← L.left, ← L.right]
    exact (exact_word L.opened L.paired (key i) k ha hh hc
      (div_nonneg hs (pow_nonneg pr.le _)) L.op p L.sq x y).mul_left (a x i)
  unfold Transfer.family
  rw [(sm.hasSum.sigma eq).tsum_eq]
  exact sm.hasSum

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.original_table
