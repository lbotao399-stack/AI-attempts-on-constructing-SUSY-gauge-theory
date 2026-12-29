import XuGap.OriginalShortRootedPackingHit851
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
namespace XuGap.NativeSchwartz
noncomputable section
variable {S L:Type*}[Fintype L]
/-- Literal fixed-site root roster and each physical typed-seed
neighbor roster. For each actual seed component choose one
deterministic depth-first spanning-tree walk; all visited seeds,
with their types, determine the component. Encode only that walk:
no tags, unused sector patterns or choice of tree adds a label. -/
theorem originalShortSeedWalkCount851
    (n A D:ℕ)(roots:Finset S)(neighbors:S→Finset S)
    (hR:roots.card≤A)(hD:∀ s,(neighbors s).card≤D)
    (walk:L→Fin (n+1)→S)(hwalk:Function.Injective walk)
    (hstart:∀ l,walk l 0∈roots)
    (hstep:∀ l (i:Fin n),walk l i.succ∈neighbors (walk l i.castSucc)):
    Fintype.card L≤A*D^n:=by
  classical
  let rc : {s // s∈roots} ↪ Fin A :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using hR))
  let sc (s:S):{t // t∈neighbors s} ↪ Fin D :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using hD s))
  let code:L→Fin A×(Fin n→Fin D):=fun l=>
    (rc ⟨walk l 0,hstart l⟩,fun i=>sc (walk l i.castSucc) ⟨walk l i.succ,hstep l i⟩)
  have hcode:Function.Injective code:=by
    intro l k he
    apply hwalk
    funext i
    induction i using Fin.induction with
    | zero=>
      have hh:=congrArg Prod.fst he
      exact congrArg Subtype.val (rc.injective hh)
    | succ i ih=>
      have hh:=congrFun (congrArg Prod.snd he) i
      change sc (walk l i.castSucc) ⟨walk l i.succ,hstep l i⟩=
        sc (walk k i.castSucc) ⟨walk k i.succ,hstep k i⟩ at hh
      have hTransport (p q t:S)(e:p=q)(hp:t∈neighbors p)(hq:t∈neighbors q):
          sc p ⟨t,hp⟩=sc q ⟨t,hq⟩:=by subst q; rfl
      have hp:walk k i.succ∈neighbors (walk l i.castSucc):=by rw [ih]; exact hstep k i
      have heq:=hTransport _ _ _ ih hp (hstep k i)
      have hh' := (sc (walk l i.castSucc)).injective (hh.trans heq.symm)
      exact congrArg Subtype.val hh'
  have hc:=Fintype.card_le_of_injective code hcode
  simpa [Fintype.card_pi] using hc
#print axioms originalShortSeedWalkCount851
end
end XuGap.NativeSchwartz
