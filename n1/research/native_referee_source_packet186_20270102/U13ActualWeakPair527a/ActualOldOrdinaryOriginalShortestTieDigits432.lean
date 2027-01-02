import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
noncomputable section
namespace Step17Source.Occupied.Marked
variable {N:ℕ}[NeZero N]
def actualOldOrdinaryShortestTieDigits432 (r:ZMod N):List ℤ:=
  if 2*r.val<N then [(r.val:ℤ)] else if N<2*r.val then [(r.val:ℤ)-(N:ℤ)] else [(r.val:ℤ),(r.val:ℤ)-(N:ℤ)]

theorem actualOldOrdinaryShortestTieLength432(r:ZMod N):
    1≤(actualOldOrdinaryShortestTieDigits432 r).length ∧ (actualOldOrdinaryShortestTieDigits432 r).length≤2:=by
  unfold actualOldOrdinaryShortestTieDigits432;split_ifs <;> simp

theorem actualOldOrdinaryShortestTieMember432(r:ZMod N)(d:ℤ)(hd:d∈actualOldOrdinaryShortestTieDigits432 r):
    (d:ZMod N)=r ∧ -(N:ℤ)≤2*d ∧ 2*d≤(N:ℤ):=by
  have hr:r.val<N:=ZMod.val_lt r
  have hc:((r.val:ℤ):ZMod N)=r:=by exact_mod_cast ZMod.natCast_zmod_val r
  unfold actualOldOrdinaryShortestTieDigits432 at hd
  split_ifs at hd with h1 h2
  · have he:d=(r.val:ℤ):=by simpa using hd
    subst d;exact ⟨hc,by omega,by omega⟩
  · have he:d=(r.val:ℤ)-(N:ℤ):=by simpa using hd
    subst d;refine ⟨?_,by omega,by omega⟩;rw [Int.cast_sub,hc];simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with he|he
    · subst d;exact ⟨hc,by omega,by omega⟩
    · subst d;refine ⟨?_,by omega,by omega⟩;rw [Int.cast_sub,hc];simp

def actualOldOrdinaryShortestDigit432 (r:ZMod N)(b:Bool):ℤ:=
  if 2*r.val<N then (r.val:ℤ) else if N<2*r.val then (r.val:ℤ)-(N:ℤ)
  else if b then (r.val:ℤ) else (r.val:ℤ)-(N:ℤ)

theorem actualOldOrdinaryShortestDigitMember432 (r:ZMod N)(b:Bool):
    actualOldOrdinaryShortestDigit432 r b∈actualOldOrdinaryShortestTieDigits432 r:=by
  unfold actualOldOrdinaryShortestDigit432 actualOldOrdinaryShortestTieDigits432
  split_ifs <;> simp_all

theorem actualOldOrdinaryShortestDigitTieAverage432 (r:ZMod N)(f:ℤ→ℝ):
    (∑ b:Bool,(1/2:ℝ)*f (actualOldOrdinaryShortestDigit432 r b)) =
      ((actualOldOrdinaryShortestTieDigits432 r).map f).sum / ((actualOldOrdinaryShortestTieDigits432 r).length:ℝ):=by
  have hb:(Finset.univ:Finset Bool)={false,true}:=by decide
  rw [hb]
  rw [Finset.sum_insert (by decide : false ∉ ({true}:Finset Bool)),Finset.sum_singleton]
  by_cases h1:2*r.val<N
  · simp [actualOldOrdinaryShortestDigit432,actualOldOrdinaryShortestTieDigits432,h1] <;> ring
  · by_cases h2:N<2*r.val
    · simp [actualOldOrdinaryShortestDigit432,actualOldOrdinaryShortestTieDigits432,h1,h2] <;> ring
    · simp [actualOldOrdinaryShortestDigit432,actualOldOrdinaryShortestTieDigits432,h1,h2] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestTieLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestTieMember432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestDigitMember432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestDigitTieAverage432
