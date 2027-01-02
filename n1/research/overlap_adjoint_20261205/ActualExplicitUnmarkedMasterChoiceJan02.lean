import ActualExplicitProvenanceChainFiberJan02
import ActualUnmarkedPriorChoiceJan02

namespace ActualExplicitProvenanceChainFiberJan02
variable {α:Type} [DecidableEq α]
theorem validEmptyUniqueJan02
    (cs:List (Finset α×Finset α))(h:valid ∅ cs):
    cs=List.replicate cs.length (∅,∅):=by
  induction cs with
  | nil=>rfl
  | cons p cs ih=>
    rcases h with ⟨_,hu,ht⟩
    have hL:p.1=∅:=by
      have hsub:p.1⊆(∅:Finset α):=hu ▸ Finset.subset_union_left
      simpa using hsub
    have hR:p.2=∅:=by
      have hsub:p.2⊆(∅:Finset α):=hu ▸ Finset.subset_union_right
      simpa using hsub
    have hb:p=(∅,∅):=Prod.ext hL hR
    subst p
    simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
    exact ih ht
end ActualExplicitProvenanceChainFiberJan02
