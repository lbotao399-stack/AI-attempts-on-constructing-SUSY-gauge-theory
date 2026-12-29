import Mathlib.Data.Complex.Basic

/-! Backward physical conditional reading on the original
fine-to-coarse raw history. Sites, retained rosters and state types
may vary at every step. Equality of complete local one-step
conditional reads propagates to all finite depths; no independent
local kernel, initial joint draw or signed Gibbs measure is supplied. -/
namespace XuGap.ActualStationaryRawHistoryRead944
def rawHistory (S:ℕ→Type*) (K:∀ j,(S j→ℂ)→S (j+1)→ℂ)
    (F:S 0→ℂ): (N:ℕ)→S N→ℂ
  | 0=>F
  | j+1=>K j (rawHistory S K F j)

theorem relatedRawHistory (S T:ℕ→Type*)
    (K:∀ j,(S j→ℂ)→S (j+1)→ℂ)
    (L:∀ j,(T j→ℂ)→T (j+1)→ℂ)
    (R:∀ j,S j→T j→Prop) (F:S 0→ℂ) (G:T 0→ℂ)
    (h0:∀ x y,R 0 x y→F x=G y)
    (hstep:∀ j (f:S j→ℂ) (g:T j→ℂ),
      (∀ x y,R j x y→f x=g y)→
      ∀ x y,R (j+1) x y→K j f x=L j g y)
    (N:ℕ) (x:S N) (y:T N) (hxy:R N x y):
    rawHistory S K F N x=rawHistory T L G N y:=by
  induction N with
  | zero=>exact h0 x y hxy
  | succ j ih=>
    exact hstep j _ _ ih x y hxy

/-- Exact factorization through actual retained local history state.
The local conditional reads must be the marginal of the true raw step,
not a chosen second measure. -/
theorem factorRawHistory (S T:ℕ→Type*)
    (K:∀ j,(S j→ℂ)→S (j+1)→ℂ)
    (L:∀ j,(T j→ℂ)→T (j+1)→ℂ)
    (P:∀ j,S j→T j) (G:T 0→ℂ)
    (hstep:∀ j (g:T j→ℂ), K j (fun x=>g (P j x))=
      fun x=>L j g (P (j+1) x))
    (N:ℕ):
    rawHistory S K (fun x=>G (P 0 x)) N=fun x=>rawHistory T L G N (P N x):=by
  induction N with
  | zero=>rfl
  | succ j ih=>
    change K j (rawHistory S K (fun x=>G (P 0 x)) j)=
      fun x=>L j (rawHistory T L G j) (P (j+1) x)
    rw [ih,hstep]

end XuGap.ActualStationaryRawHistoryRead944
#print axioms XuGap.ActualStationaryRawHistoryRead944.relatedRawHistory
#print axioms XuGap.ActualStationaryRawHistoryRead944.factorRawHistory
