import ActualOldOrdinaryAliasRestrictedKernel432
import ActualOldOrdinaryEndNormalVector432
/-! Same actual real Gram-derived dual particle normal right-hand
AG z for a genuine coarse empty z. Actual restricted kernel
uniqueness forces PFᵀW⁻¹AG z=0 and (1-H)GᵀW⁻¹AG z=z.
No independent inverse choice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasParticleNormal432(L m:ℕ)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(H:Matrix (Fin 4) (Fin 4) ℂ)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Xc Y:Matrix (Fin 2) (Fin 2) ℂ)
    (hR:∀l z,actualOldOrdinarySpinMinusRead432 (P l*ᵥ z)=
      X l*ᵥactualOldOrdinarySpinPlusRead432 (P l*ᵥ z))
    (hK:∀z,H*ᵥz=0↔actualOldOrdinarySpinPlusRead432 z=-(Y*ᵥactualOldOrdinarySpinMinusRead432 z))
    (hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l)
    (hUnit:IsUnit (1+Xc*Y).det)
    (hP:let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P; Pa*Pa=Pa)
    (hC:(1-H)*(1-H)=1-H)
    (hdet:let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
      let F:=actualOldOrdinaryVariableAFAlias432 L m p
      let G:=actualOldOrdinaryVariableAGAlias432 L m p
      IsUnit (F*Pa*Fᵀ+G*(1-H)*Gᵀ).det)
    (z:Fin 4→ℂ)(hz:(1-H)*ᵥz=z):
    let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
    let F:=actualOldOrdinaryVariableAFAlias432 L m p
    let G:=actualOldOrdinaryVariableAGAlias432 L m p
    let W:=F*Pa*Fᵀ+G*(1-H)*Gᵀ
    let y:=W⁻¹*ᵥ(G*ᵥz)
    Pa*ᵥ(Fᵀ*ᵥy)=0 ∧ (1-H)*ᵥ(Gᵀ*ᵥy)=z:=by
  let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
  let F:=actualOldOrdinaryVariableAFAlias432 L m p
  let G:=actualOldOrdinaryVariableAGAlias432 L m p
  let W:=F*Pa*Fᵀ+G*(1-H)*Gᵀ
  let y:=W⁻¹*ᵥ(G*ᵥz)
  let u:=Pa*ᵥ(Fᵀ*ᵥy)
  let v:=(1-H)*ᵥ(Gᵀ*ᵥy)
  have hUV:=actualOldOrdinaryEndNormalVector432 Pa (1-H) F Fᵀ G Gᵀ hP hC hdet (G*ᵥz)
  have hu:u=(Pa*Fᵀ*W⁻¹)*ᵥ(G*ᵥz):=by simp [u,y,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hv:v=((1-H)*Gᵀ*W⁻¹)*ᵥ(G*ᵥz):=by simp [v,y,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  change Pa*ᵥ((Pa*Fᵀ*W⁻¹)*ᵥ(G*ᵥz))=(Pa*Fᵀ*W⁻¹)*ᵥ(G*ᵥz) ∧
    (1-H)*ᵥ(((1-H)*Gᵀ*W⁻¹)*ᵥ(G*ᵥz))=((1-H)*Gᵀ*W⁻¹)*ᵥ(G*ᵥz) ∧
    F*ᵥ((Pa*Fᵀ*W⁻¹)*ᵥ(G*ᵥz))+G*ᵥ(((1-H)*Gᵀ*W⁻¹)*ᵥ(G*ᵥz))=G*ᵥz at hUV
  rw [←hu,←hv] at hUV
  have hdiff:(1-H)*ᵥ(v-z)=v-z:=by rw [Matrix.mulVec_sub,hUV.2.1,hz]
  have h0:F*ᵥu+G*ᵥ(v-z)=0:=by
    rw [Matrix.mulVec_sub]
    calc
      _=(F*ᵥu+G*ᵥv)-G*ᵥz:=by abel
      _=0:=by rw [hUV.2.2,sub_self]
  have hh:=actualOldOrdinaryAliasRestrictedKernel432 L m p P H X Xc Y hR hK hGraph hUnit u (v-z) hUV.1 hdiff h0
  exact ⟨hh.1,sub_eq_zero.mp hh.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasParticleNormal432
