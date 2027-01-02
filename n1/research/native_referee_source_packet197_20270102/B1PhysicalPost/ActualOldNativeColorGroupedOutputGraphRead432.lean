import ActualOldNativeGroupedBandPaths432
import ActualOldNativePhysicalWickPrimitiveAlgebra432
import ActualCountablePathReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable {m:ℕ}[NeZero m]{Read:Type}
local notation "Spin"=>ActualOldNativeSpinSite432 m

def actualOldNativeColorGroupedOutputGraph432
    (raw flat:ActualCountableColorPath Spin Spin Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (L:ℕ)(Ustar:Config m)(readC:Link m→List Read)(a:ℝ):
    ActualCountableColorPath Spin Spin Read where
  Path:=raw.Path
  coeff i j p:=raw.coeff i j p-flat.coeff i j (shape i j p)*
    actualOldNativeAdjointBlock432 (signedTransport Ustar i.1
      (canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))))
  lift:=raw.lift
  reads i j p:=raw.reads i j p++(actualRouteReads i.1
    (canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ)))).flatMap readC
  weight i j p:=raw.weight i j p*Real.exp
    (a*L*(canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))).length)
  weight_nonneg i j p:=mul_nonneg (raw.weight_nonneg i j p) (Real.exp_pos _).le

def actualOldNativeColorGroupedOutputGraphRead432
    {raw raw' flat:ActualCountableColorPath Spin Spin Read}{agree:Read→Prop}
    (h:ActualCountablePathReadAgreement432 raw raw' agree)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (L:ℕ)(U V:Config m)(readC:Link m→List Read)(a:ℝ)
    (hr:∀l,(∀b∈readC l,agree b)→U l=V l):
    ActualCountablePathReadAgreement432
      (actualOldNativeColorGroupedOutputGraph432 raw flat shape L U readC a)
      (actualOldNativeColorGroupedOutputGraph432 raw' flat (fun i j=>(h.shape i j).symm.trans (shape i j)) L V readC a) agree where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads i j p:=by
    change raw.reads i j p++_ =raw'.reads i j (h.shape i j p)++_
    rw [h.sameReads,h.sameLift] <;> rfl
  sameWeight i j p:=by
    change raw.weight i j p * _=raw'.weight i j (h.shape i j p)*_
    rw [h.sameWeight,h.sameLift] <;> rfl
  coefficient i j p hp:=by
    let route:=canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))
    have hRaw:=h.coefficient i j p (fun e he=>hp e (List.mem_append.mpr (Or.inl he)))
    have hTrans:signedTransport U i.1 route=signedTransport V i.1 route:=by
      apply actualTransportReads
      intro l hl
      apply hr
      intro e he
      exact hp e (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨l,hl,he⟩)))
    have hLift:canonicalRoute (fun μ=>raw'.lift i j (h.shape i j p) μ/(L:ℤ))=route:=by
      rw [←h.sameLift]
    change raw.coeff i j p-flat.coeff i j (shape i j p)*actualOldNativeAdjointBlock432 (signedTransport U i.1 route)=
      raw'.coeff i j (h.shape i j p)-flat.coeff i j (shape i j ((h.shape i j).symm (h.shape i j p)))*
        actualOldNativeAdjointBlock432 (signedTransport V i.1 (canonicalRoute (fun μ=>raw'.lift i j (h.shape i j p) μ/(L:ℤ))))
    rw [hRaw,hLift,hTrans,Equiv.symm_apply_apply]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorGroupedOutputGraph432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorGroupedOutputGraphRead432
