import GroupedPaths.MeasuredTable

/-! The signed table polynomial is evaluated before the countable sum over input words. The full coefficient is measurable even if the chosen path labels are uncountable. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [MeasurableSpace Ω] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

variable {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 ActualWickTablePolynomial851

variable {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ} [LinearOrder (SignedSlot G)]
    {I : Type} {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots F) (w : ℝ)
    {a : Ω → I → ℂ}

theorem Transfer.Measured.word (h : V.Measured) (k : Resolves V.projection V.compressed C)
    (d : MeasuredInput Pplus J₀ Pminus P₁) {j : ℕ} (l : Fin j ↪ ActualSlots F)
    (y : Finset (SignedSlot G)) :
    Measurable (fun x => V.word C Pplus J₀ Pminus P₁ l w x y) := by
  obtain ⟨m,p,b,_⟩ := h.ends k
  exact measured_word (d.open_end p b) (d.pair m) l w y

theorem Transfer.Measured.family [Countable I] (h : V.Measured)
    (k : Resolves V.projection V.compressed C) (d : MeasuredInput Pplus J₀ Pminus P₁)
    (hm : ∀ i, Measurable (fun x => a x i)) (y : Finset (SignedSlot G)) :
    Measurable (fun x => V.family C Pplus J₀ Pminus P₁ key w a x y) :=
  Measurable.tsum (f := fun i x => a x i * V.word C Pplus J₀ Pminus P₁ (key i) w x y)
    (fun i => (hm i).mul (h.word w k d (key i) y))

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Transfer.Measured.word
#print axioms XuGap.GroupedPaths.Transfer.Measured.family
