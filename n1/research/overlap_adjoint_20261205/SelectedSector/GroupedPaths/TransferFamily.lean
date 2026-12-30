import GroupedPaths.WholeFamily

/-! All word lengths, ordered signed keys and actual exterior outputs. The bound on the input family is local to the field being evaluated. -/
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

def Transfer.word (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ)
    (Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ) {m : ℕ}
    (key : Fin m ↪ ActualSlots F) (w : ℝ) (x : Ω) : Finset (SignedSlot G) → ℂ :=
  wordRead (physicalOpen (Pplus x) (J₀ x) (Pminus x) (P₁ x)
      (V.particleEnd C x) (V.holeEnd C x))
    (physicalPair (Pplus x) (J₀ x) (Pminus x) (P₁ x) (V.internal C x)) key w

def Transfer.family (V : Transfer Ω F G J) (C : Ω → Matrix (F ⊕ G) J ℂ)
    (Pplus J₀ Pminus P₁ : Ω → Matrix F F ℂ) (key : ∀ i, Fin (n i) ↪ ActualSlots F)
    (w : ℝ) (a : Ω → I → ℂ) (x : Ω) (out : Finset (SignedSlot G)) : ℂ :=
  ∑' i, a x i * V.word C Pplus J₀ Pminus P₁ (key i) w x out

omit [DecidableEq G] [DecidableEq J] in
theorem EndBounds.family (z : EndBounds α t δ e r V C)
    (ht : SmallChart t δ) (ha : 0 ≤ α) (he : 0 ≤ e)
    (d : IncomingData α rp rm sj p Pplus J₀ Pminus P₁)
    (hw : 0 < w) (hu : 0 < u)
    (budget : max (rp*sj+rm) (max p 1) * (e+40*δ*t^16) +
      (max (rp*sj+rm) (max p 1) * (3*t^5) * (max (rp*sj) rm+p+1))/(u*w^2) ≤ u)
    (a : Ω → I → ℂ) (x : Ω) {B : ℝ}
    (price : ∀ v : Finset I, ∑ i ∈ v, ‖a x i‖ * u^(n i) ≤ B) :
    (∀ out, Summable (fun i => a x i * V.word C Pplus J₀ Pminus P₁ (key i) w x out)) ∧
    (∑ out, ‖V.family C Pplus J₀ Pminus P₁ key w a x out‖) ≤ B :=
  family_total (fun i => V.word C Pplus J₀ Pminus P₁ (key i) w x) (a x) (fun i => u^(n i))
    (fun i => (z.word ht ha he d (key i) hw hu budget x).1) price

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Transfer.word
#print axioms XuGap.GroupedPaths.Transfer.family
#print axioms XuGap.GroupedPaths.EndBounds.family
