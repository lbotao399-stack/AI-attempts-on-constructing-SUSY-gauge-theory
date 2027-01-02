import GroupedPaths.LetterWindow

/-! The complete input family at the original block width. The coarse reverse price is retained in the hypotheses but is absent from the output cap. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

open OriginalActualThreeListArgumentMatrices948
variable {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}
    {e r rp rm sj p : ℝ}
    {Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ}

variable [LinearOrder (SignedSlot G)]
    {I : Type} {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots F)
    {w u : ℝ}

omit [DecidableEq G] [DecidableEq J] in
theorem EndBounds.width (h : EndBounds α t δ e r V C)
    (ht : SmallChart t δ) (ha : 0 ≤ α) (he : 0 ≤ e)
    (d : IncomingData α rp rm sj p Pplus J₀ Pminus P₁)
    {z K D : ℝ} (hz : 1 ≤ z) (hk : 1 ≤ K) (scale : t = K*z^2)
    (hd : 0 ≤ D) (fee : e ≤ D/z^3) (hw : 0 < w)
    (pay : 3 * max (rp*sj+rm) (max p 1) * (max (rp*sj) rm+p+1) * K^5 * (z^2)^8 ≤ w^2)
    (a : Ω → I → ℂ) (x : Ω) {B : ℝ}
    (price : ∀ v : Finset I, ∑ i ∈ v, ‖a x i‖ *
      ((max (rp*sj+rm) (max p 1)*(D+1)+1)/z^3)^(n i) ≤ B) :
    (∀ out, Summable (fun i => a x i * V.word C Pplus J₀ Pminus P₁ (key i) w x out)) ∧
    (∑ out, ‖V.family C Pplus J₀ Pminus P₁ key w a x out‖) ≤ B := by
  have p0 := d.proj
  have m0 := d.neg
  have c := letter_window hz hk scale ht
    (show 0 ≤ max (rp*sj+rm) (max p 1) from le_max_of_le_right (le_max_of_le_right zero_le_one))
    (show 0 ≤ max (rp*sj) rm+p+1 from
      add_nonneg (add_nonneg (le_max_of_le_right m0) p0) zero_le_one) hd fee hw pay
  exact h.family key ht ha he d hw c.1 c.2 a x price

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.EndBounds.width
