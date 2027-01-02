import ActualOldNativeRegisteredFineSecondaryRead432
import ActualOldNativeRegisteredResidueCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F" => RegisteredFace n
local notation "B" => Link m
local notation "C" => RegisteredFace m
local notation "IR" => InputRow F B
variable (L:ℕ)(hL:0<L)(R:ℕ)
-- Literal actual old registeredCellHit and physical mixed displacement.
-- Keep the names separate from the analytic-only legacy import so that
-- selected graph can use the current coherent narrow geometry graph.
def actualOldNativeMixedCellHit432(x:Site n)(z:LiftVector)(y:Site m):Prop:=
  ∀i,(nativeCenteredParent (m:=m) L x) i+(z i:ZMod m)=toNativeSite y i
def actualOldNativeMixedRoute432(x:Site n)(z:LiftVector):List Step:=
  canonicalRoute (fun i=>(L:ℤ)*z i-actualCenteredMidResidue L (registeredResidue L hL x) i)
def actualOldNativeMixedPossible432(x:Site n)(y:Site m):Prop:=
  ∃u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    actualOldNativeMixedCellHit432 L x z y ∧ (actualOldNativeMixedRoute432 L hL x z).length≤R
local notation "DT" => HistTwo⊕HistTwo
-- Same exact actual doubled positive face label. The two flat symbols are
-- original fixed MfCell(r) and Mn; no numerical source replacement.
def actualOldNativeDoubledFace432(I:HistTwo)(j:Fin 2):DT:=
  if j=0 then .inl I else .inr I
def actualOldNativeRegisteredMixedEntry432(Fmf:LiftVector→FlatSymbol DT DT)
    (Ubar:Config n)(x:Site n)(y:Site m)(a b:DT)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let r:=actualCenteredMidResidue L (registeredResidue L hL x)
    if actualOldNativeMixedCellHit432 L x z y then
      actualPrescribedGaugePathCoefficient (Fmf r) z Ubar R x (actualOldNativeMixedRoute432 L hL x z) a b ca cb
    else 0
theorem actualOldNativeRegisteredMixedEntryZero432(Fmf:LiftVector→FlatSymbol DT DT)
    (Ubar:Config n)(x:Site n)(y:Site m)(a b:DT)(ca cb:Fin 3)
    (h:¬actualOldNativeMixedPossible432 L hL R x y):
    actualOldNativeRegisteredMixedEntry432 L hL R Fmf Ubar x y a b ca cb=0:=by
  classical
  unfold actualOldNativeRegisteredMixedEntry432
  apply Finset.sum_eq_zero
  intro u hu
  dsimp
  split
  · rename_i hHit
    have hCut:¬(actualOldNativeMixedRoute432 L hL x (boundedLiftVector R u)).length≤R:=
      fun hz=>h ⟨u,hHit,hz⟩
    simp [actualPrescribedGaugePathCoefficient,hCut]
  · rfl

def actualOldNativeRegisteredMStructural432(i:IR)(q:CC C):Prop:=
  match i with
  | .inl p=>actualOldNativeMixedPossible432 L hL R p.1.1 q.1.1
  | .inr b=>actualOldSameLevelPossible432 (R/L) b.1.1 q.1.1

def actualOldNativeRegisteredM432(Fmf:LiftVector→FlatSymbol DT DT)(Fmn:FlatSymbol (Fin 4) DT)
    (Ubar:Config n)(W:Config m):Matrix IR (CC C) ℝ:=
  fun i q=>match i with
    | .inl p=>actualOldNativeRegisteredMixedEntry432 L hL R Fmf Ubar p.1.1 q.1.1
        (actualOldNativeDoubledFace432 p.1.2 p.2.1) (actualOldNativeDoubledFace432 q.1.2 q.2.1) p.2.2 q.2.2
    | .inr b=>actualCanonicalGaugeCoefficient Fmn W (R/L) b.1.1 q.1.1 b.1.2
        (actualOldNativeDoubledFace432 q.1.2 q.2.1) b.2 q.2.2

theorem actualOldNativeRegisteredMStructuralZero432(Fmf:LiftVector→FlatSymbol DT DT)
    (Fmn:FlatSymbol (Fin 4) DT)(Ubar:Config n)(W:Config m)(i:IR)(q:CC C)
    (h:¬actualOldNativeRegisteredMStructural432 L hL R i q):
    actualOldNativeRegisteredM432 L hL R Fmf Fmn Ubar W i q=0:=by
  cases i with
  | inl p=>exact actualOldNativeRegisteredMixedEntryZero432 L hL R Fmf Ubar p.1.1 q.1.1 _ _ _ _ h
  | inr b=>exact actualOldSameLevelEntryStructuralZero432 Fmn W (R/L) b.1.1 q.1.1 _ _ _ _ h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMixedEntryZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMStructuralZero432
