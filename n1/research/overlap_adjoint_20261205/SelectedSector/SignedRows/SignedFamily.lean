import SignedRows.PhysicalEnds

/-! No dimension loss when all signed output coefficients and the complete input family are summed. The price applies at each field separately. -/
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

theorem wordRows.word (d : wordRows V C Pplus J₀ Pminus P₁ s q)
    (hh : 0 < h) {m : ℕ} (l : Fin m ↪ ActualSlots F) (x : Ω) :
    ∑ y, ‖V.word C Pplus J₀ Pminus P₁ l h x y‖ ≤
      (Real.sqrt ((1+q^2)*(1+(h*s)^2))/h)^m :=
  signed_read _ _ l hh (d x).opened (d x).paired

theorem wordRows.pieces (d : wordRows V C Pplus J₀ Pminus P₁ s q)
    (hh : 0 < h) (x : Ω)
    (price : ∀ u : Finset I, ∑ i ∈ u, ‖a x i‖ *
      (Real.sqrt ((1+q^2)*(1+(h*s)^2))/h)^(n i) ≤ B₀) :
    Summable (fun i => ∑ y, ‖a x i * V.word C Pplus J₀ Pminus P₁ (key i) h x y‖) ∧
    (∑' i, ∑ y, ‖a x i * V.word C Pplus J₀ Pminus P₁ (key i) h x y‖) ≤ B₀ :=
  family_mass (fun i => V.word C Pplus J₀ Pminus P₁ (key i) h x) (a x)
    (fun i => (Real.sqrt ((1+q^2)*(1+(h*s)^2))/h)^(n i))
    (fun i => d.word hh (key i) x) price

theorem wordRows.family (d : wordRows V C Pplus J₀ Pminus P₁ s q)
    (hh : 0 < h) (x : Ω)
    (price : ∀ u : Finset I, ∑ i ∈ u, ‖a x i‖ *
      (Real.sqrt ((1+q^2)*(1+(h*s)^2))/h)^(n i) ≤ B₀) :
    (∀ y, Summable (fun i => a x i * V.word C Pplus J₀ Pminus P₁ (key i) h x y)) ∧
    (∑ y, ‖V.family C Pplus J₀ Pminus P₁ key h a x y‖) ≤ B₀ :=
  family_total (fun i => V.word C Pplus J₀ Pminus P₁ (key i) h x) (a x)
    (fun i => (Real.sqrt ((1+q^2)*(1+(h*s)^2))/h)^(n i))
    (fun i => d.word hh (key i) x) price

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.wordRows.word
#print axioms XuGap.SignedRows.wordRows.pieces
#print axioms XuGap.SignedRows.wordRows.family
