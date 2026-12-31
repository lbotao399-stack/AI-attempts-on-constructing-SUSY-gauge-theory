import OriginalActualSeedWalkLabel851
import Mathlib.Tactic

/-! Actual generated (12.10) connected-set hit count. Root
and neighbor rosters are the literal typed physical ones;
the injective walk input is derived from graph connectedness
and true selected seed-set recovery. The finite code is the
same argument as archived OriginalShortSeedWalkCount851,
but the walk roster is produced here. -/
namespace XuGap.ActualSeedCoverWalk851
open SimpleGraph
noncomputable section
variable {V Lab:Type}[Fintype V][DecidableEq V][Fintype Lab]

omit [Fintype V] in theorem actualGeneratedSeedWalkCount (G:SimpleGraph V)(m A D:ℕ)(hm:0<m)
    (S:Lab→Finset V)(root:Lab→V)
    (hsize:∀l,(S l).card=m)(hroot:∀l,root l∈S l)
    (hconn:∀l,(G.induce (↑(S l):Set V)).Connected)
    (hS:Function.Injective S)
    (roots:Finset V)(neighbors:V→Finset V)
    (hR:roots.card≤A)(hD:∀s,(neighbors s).card≤D)
    (hr:∀l,root l∈roots)(hn:∀s t,G.Adj s t→t∈neighbors s):
    Fintype.card Lab≤A*D^(2*m-2):=by
  classical
  obtain ⟨walk,hinj,hstart,hstep,_⟩:=actualSeedLabelWalks G m hm S root hsize hroot hconn hS
  let N:=2*m-2
  have hN:N+1=2*m-1:=by dsimp [N];omega
  let W:Lab→Fin (N+1)→V:=fun l i=>walk l (Fin.cast hN i)
  have hW:Function.Injective W:=by
    intro a b he
    apply hinj
    funext i
    have hh:=congrFun he (Fin.cast hN.symm i)
    simpa [W] using hh
  have h0 (l:Lab):W l 0∈roots:=by
    change walk l (Fin.cast hN 0)∈roots
    have e:Fin.cast hN (0:Fin (N+1))=⟨0,by omega⟩:=Fin.ext rfl
    rw [e,hstart l]
    exact hr l
  have hs(l:Lab)(i:Fin N):W l i.succ∈neighbors (W l i.castSucc):=by
    apply hn
    change G.Adj (walk l (Fin.cast hN i.castSucc)) (walk l (Fin.cast hN i.succ))
    have hi:i.val<2*m-2:=i.isLt
    have e1:Fin.cast hN i.castSucc=⟨i.val,by omega⟩:=Fin.ext rfl
    have e2:Fin.cast hN i.succ=⟨i.val+1,by omega⟩:=Fin.ext rfl
    rw [e1,e2]
    exact hstep l i
  let rc : {s // s∈roots} ↪ Fin A :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using hR))
  let sc (s:V):{t // t∈neighbors s} ↪ Fin D :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using hD s))
  let code:Lab→Fin A×(Fin N→Fin D):=fun l=>
    (rc ⟨W l 0,h0 l⟩,fun i=>sc (W l i.castSucc) ⟨W l i.succ,hs l i⟩)
  have hcode:Function.Injective code:=by
    intro l k he
    apply hW
    funext i
    induction i using Fin.induction with
    | zero=>
      exact congrArg Subtype.val (rc.injective (congrArg Prod.fst he))
    | succ i ih=>
      have hh:=congrFun (congrArg Prod.snd he) i
      change sc (W l i.castSucc) ⟨W l i.succ,hs l i⟩=
        sc (W k i.castSucc) ⟨W k i.succ,hs k i⟩ at hh
      have hTransport (p q t:V)(e:p=q)(hp:t∈neighbors p)(hq:t∈neighbors q):
          sc p ⟨t,hp⟩=sc q ⟨t,hq⟩:=by subst q;rfl
      have hp:W k i.succ∈neighbors (W l i.castSucc):=by rw [ih];exact hs k i
      have heq:=hTransport _ _ _ ih hp (hs k i)
      exact congrArg Subtype.val ((sc (W l i.castSucc)).injective (hh.trans heq.symm))
  have hc:=Fintype.card_le_of_injective code hcode
  simpa [Fintype.card_pi,N] using hc

end
end XuGap.ActualSeedCoverWalk851
#print axioms XuGap.ActualSeedCoverWalk851.actualGeneratedSeedWalkCount
