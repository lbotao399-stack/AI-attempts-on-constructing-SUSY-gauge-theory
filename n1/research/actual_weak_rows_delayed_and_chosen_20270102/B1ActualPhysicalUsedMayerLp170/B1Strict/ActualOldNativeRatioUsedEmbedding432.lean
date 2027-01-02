import ActualOldNativeRatioOccurrenceCore432
/-! Same actual ratio label on literal used active subset. Reindex
ONLY endpoints via the true used embedding, all physical intermediate
G list entries unchanged, all repeats retained. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
noncomputable section
variable {G I J:Type}
def actualOldNativeRatioEndpointEmbed432(e:J↪I):RatioLabel G J→RatioLabel G I
  | .linear i=>.linear (e i)
  | .quadratic i k x p=>.quadratic (e i) (e k) x p

theorem actualOldNativeRatioEndpointEmbedInj432(e:J↪I):Function.Injective (actualOldNativeRatioEndpointEmbed432 (G:=G) e):=by
  intro a b h
  cases a <;> cases b <;> simp [actualOldNativeRatioEndpointEmbed432,e.injective.eq_iff] at h ⊢ <;> tauto

theorem actualOldNativeRatioUsedLabelLift432[DecidableEq I](S:Finset I)(l:RatioLabel G I)
    (h:∀i∈ratioEndpoints l,i∈S):
    ∃l':RatioLabel G S,actualOldNativeRatioEndpointEmbed432 (⟨Subtype.val,Subtype.val_injective⟩:S↪I) l'=l:=by
  cases l with
  | linear i=>exact ⟨.linear ⟨i,h i (by simp [ratioEndpoints])⟩,rfl⟩
  | quadratic i k x p=>exact ⟨.quadratic ⟨i,h i (by simp [ratioEndpoints])⟩ ⟨k,h k (by simp [ratioEndpoints])⟩ x p,rfl⟩

variable [Fintype G][DecidableEq G][Fintype I][DecidableEq I][Fintype J][DecidableEq J]
theorem actualOldNativeRatioUsedLabelReadback432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(e:J↪I)(z:I→ℝ)(l:RatioLabel G J):
    ratioExponent A O j β g (e.trans loc) (z∘e) l=
      ratioExponent A O j β g loc z (actualOldNativeRatioEndpointEmbed432 e l) ∧
    ratioPrice A O j β g (e.trans loc) l=
      ratioPrice A O j β g loc (actualOldNativeRatioEndpointEmbed432 e l) ∧
    ratioFullReads (e.trans loc) l=ratioFullReads loc (actualOldNativeRatioEndpointEmbed432 e l):=by
  cases l <;> exact ⟨rfl,rfl,rfl⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEndpointEmbedInj432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedLabelLift432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedLabelReadback432
