import ConnectedGas.Inherited

/-! Remove the auxiliary numbering from the exterior read. The result depends only on the solved rectangular transfer and the physical matrices on this chart. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths
open OriginalActualThreeListArgumentMatrices948 OriginalOffcapInheritedThreeListPair948
variable {Ω f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f]
    [LinearOrder (SignedSlot g)] {n : I → ℕ} {N : ℕ} {α s q h : ℝ}
    {V : Transfer Ω f g J} {D : Ω → Matrix (f ⊕ g) J ℂ}
    {Pplus J₀ Pminus P : Ω → Matrix f f ℂ}
    (L : physicalLayers α s q V D Pplus J₀ Pminus P)
    (e : Fin N ≃ ActualSlots f) (key : ∀ i, Fin (n i) ↪ SignedSlot f)

open ActualWickTablePolynomial851

omit [LinearOrder (SignedSlot g)] in
theorem intrinsic_skew (M : Matrix f f ℂ) (x : Ω) (i j : SignedSlot f) :
    physicalPair (Pplus x) (J₀ x) (Pminus x) (P x) M (inherited f i) (inherited f j) +
      physicalPair (Pplus x) (J₀ x) (Pminus x) (P x) M (inherited f j) (inherited f i) = 0 := by
  simp only [physicalPair,continuedPair,inherited,Function.Embedding.coeFn_mk,actualSide,if_true]
  ring

def intrinsic (V : Transfer Ω f g J) (D : Ω → Matrix (f ⊕ g) J ℂ)
    (Pplus J₀ Pminus P : Ω → Matrix f f ℂ) (x : Ω) (y : Finset (SignedSlot g)) :=
  observe (inherited f) (physicalPair (Pplus x) (J₀ x) (Pminus x) (P x) (V.internal D x))
    (intrinsic_skew _ x)
    (physicalOpen (Pplus x) (J₀ x) (Pminus x) (P x) (V.particleEnd D x) (V.holeEnd D x)) [] [] y

theorem original_wedge (x : Ω) (y : Finset (SignedSlot g)) (l : List (SignedSlot f)) :
    inheritRead L e x y (wedge l) =
      intrinsic V D Pplus J₀ Pminus P x y (wedge l) := by
  rw [inheritRead,intrinsic,observe_empty,observe_empty,← L.left,← L.right]
  have eq : (l.map (code e)).map e = l.map (inherited f) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => e.apply_symm_apply _
  rw [← eq,CanonicalBlocks.pull_table e]
  rfl

theorem original_order [Fintype I] (v : I → ℂ) (x : Ω) (y : Finset (SignedSlot g)) (m : ℕ) :
    inheritRead L e x y (seriesTerm (inputLists key) v m) =
      intrinsic V D Pplus J₀ Pminus P x y (seriesTerm (inputLists key) v m) := by
  rw [extract,extract]
  simp only [original_wedge]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.intrinsic_skew
#print axioms XuGap.ConnectedGas.intrinsic
#print axioms XuGap.ConnectedGas.original_wedge
#print axioms XuGap.ConnectedGas.original_order
