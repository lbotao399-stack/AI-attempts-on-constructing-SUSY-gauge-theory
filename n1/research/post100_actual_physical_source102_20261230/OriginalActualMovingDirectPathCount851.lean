import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Original MovingObserver Angle §2: for one fixed oriented fine edge
in coordinate-order lifted path, three transverse endpoint coordinates
are pinned, and two longitudinal plus three transverse coordinates
remain free. A literal fine child determines its coarse root. -/
namespace XuGap.ActualMovingDirectPathCount851
noncomputable section
variable {A:Type}[DecidableEq A]
abbrev Pos (A:Type):=Fin 4→A
abbrev Ends (A:Type):=Pos A × Pos A

def freeCoord (μ:Fin 4)(p:Ends A)(ν:Fin 4):A:=
  if ν<μ then p.2 ν else p.1 ν

/-- First endpoint x (child) has coordinates fixed before the edge
direction, second endpoint z has coordinates fixed after it. Each
free coordinate lies in its literal lifted interval B. -/
theorem actualDirectEdgeEndpointCount
    (pSet:Finset (Ends A))(B:Finset A)(μ:Fin 4)(edge:Pos A)
    (hbefore:∀ p∈pSet,∀ ν:Fin 4,ν<μ→p.1 ν=edge ν)
    (hafter:∀ p∈pSet,∀ ν:Fin 4,μ<ν→p.2 ν=edge ν)
    (hfree:∀ p∈pSet,∀ ν:Fin 4,freeCoord μ p ν∈B)
    (hlong:∀ p∈pSet,p.2 μ∈B):
    pSet.card≤B.card^5:=by
  classical
  let f : (↑pSet : Type) → ((Fin 4→(↑B:Type))×(↑B:Type)) :=
    fun p=>(fun ν=>⟨freeCoord μ p.val ν,hfree p.val p.property ν⟩,
        ⟨p.val.2 μ,hlong p.val p.property⟩)
  have hinj:Function.Injective f:=by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · funext ν
      by_cases hlt:ν<μ
      · exact (hbefore p.val p.property ν hlt).trans (hbefore q.val q.property ν hlt).symm
      · have he:=congrArg (fun x:((Fin 4→(↑B:Type))×(↑B:Type))=>(x.1 ν).val) h
        simpa [f,freeCoord,hlt] using he
    · funext ν
      by_cases hlt:ν<μ
      · have he:=congrArg (fun x:((Fin 4→(↑B:Type))×(↑B:Type))=>(x.1 ν).val) h
        simpa [f,freeCoord,hlt] using he
      · by_cases he:ν=μ
        · subst ν
          exact congrArg (fun x:((Fin 4→(↑B:Type))×(↑B:Type))=>x.2.val) h
        · have hgt:μ<ν:=lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm he)
          exact (hafter p.val p.property ν hgt).trans (hafter q.val q.property ν hgt).symm
  have h:=Fintype.card_le_of_injective f hinj
  simpa [pow_succ,Fintype.card_prod,Fintype.card_fun] using h
end
end XuGap.ActualMovingDirectPathCount851
#print axioms XuGap.ActualMovingDirectPathCount851.actualDirectEdgeEndpointCount
