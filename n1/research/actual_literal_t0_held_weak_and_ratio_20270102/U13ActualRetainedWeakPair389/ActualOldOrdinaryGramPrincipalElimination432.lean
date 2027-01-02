import ActualOldOrdinaryAliasGraphVectorReads432
/-! Exact principal alias removal for the genuine normal equation.
Using Xc=D X U (actual t_l² graph transfer), write
DX f = Xc q + D X_perp (f-Uq), q=f_0/t_0. The principal
component of f-Uq is identically zero. No estimate of the
singular X0 or independent fitted coarse graph. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
variable {A:Type*}[Fintype A][DecidableEq A]

def actualOldOrdinaryGramMaskGraph432(X:A→Matrix (Fin 2) (Fin 2) ℂ)(a₀:A):A→Matrix (Fin 2) (Fin 2) ℂ:=
  fun a=>if a=a₀ then 0 else X a

theorem actualOldOrdinaryGramPrincipalElimination432(t:A→ℂ)(X:A→Matrix (Fin 2) (Fin 2) ℂ)
    (Xc:Matrix (Fin 2) (Fin 2) ℂ)(a₀:A)(ht:t a₀≠0)
    (hGraph:Xc=∑a:A,(t a)^2•X a)(f:A×Fin 2→ℂ):
    let q:Fin 2→ℂ:=(t a₀)⁻¹•(fun i=>f (a₀,i))
    let U:=actualOldOrdinaryAliasGraphUp432 t
    let D:=actualOldOrdinaryAliasGraphDown432 t
    let G:=actualOldOrdinaryAliasGraphDiag432 X
    let G₀:=actualOldOrdinaryAliasGraphDiag432 (actualOldOrdinaryGramMaskGraph432 X a₀)
    let v:=f-U*ᵥ q
    (∀i:Fin 2,v (a₀,i)=0) ∧
    (D*G)*ᵥ f=Xc*ᵥ q+(D*G₀)*ᵥ v:=by
  let q:Fin 2→ℂ:=(t a₀)⁻¹•(fun i=>f (a₀,i))
  let U:=actualOldOrdinaryAliasGraphUp432 t
  let D:=actualOldOrdinaryAliasGraphDown432 t
  let G:=actualOldOrdinaryAliasGraphDiag432 X
  let G₀:=actualOldOrdinaryAliasGraphDiag432 (actualOldOrdinaryGramMaskGraph432 X a₀)
  let v:=f-U*ᵥ q
  have hGc:Xc=D*G*U:=hGraph.trans (actualOldOrdinaryAliasGraphCompression432 X t).symm
  have hv(i:Fin 2):v (a₀,i)=0:=by
    dsimp [v,U]
    rw [actualOldOrdinaryAliasGraphUpRead432]
    change f (a₀,i)-t a₀*((t a₀)⁻¹*f (a₀,i))=0
    rw [←mul_assoc,mul_inv_cancel₀ ht,one_mul,sub_self]
  have hMask:G*ᵥ v=G₀*ᵥ v:=by
    funext r
    obtain ⟨l,i⟩:=r
    dsimp [G,G₀]
    rw [actualOldOrdinaryAliasGraphDiagRead432,actualOldOrdinaryAliasGraphDiagRead432]
    unfold actualOldOrdinaryGramMaskGraph432
    by_cases h:l=a₀
    · subst l
      have hz:(fun j:Fin 2=>v (a₀,j))=0:=funext hv
      rw [hz,if_pos rfl,Matrix.mulVec_zero,Matrix.mulVec_zero]
    · rw [if_neg h]
  refine ⟨hv,?_⟩
  change (D*G)*ᵥ f=Xc*ᵥ q+(D*G₀)*ᵥ v
  have hf:f=v+U*ᵥ q:=by unfold v;abel
  have hm:(D*G)*ᵥ v=(D*G₀)*ᵥ v:=by rw [←Matrix.mulVec_mulVec,hMask,Matrix.mulVec_mulVec]
  rw [hf,Matrix.mulVec_add,hm,Matrix.mulVec_mulVec,←hGc,add_comm]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramPrincipalElimination432
