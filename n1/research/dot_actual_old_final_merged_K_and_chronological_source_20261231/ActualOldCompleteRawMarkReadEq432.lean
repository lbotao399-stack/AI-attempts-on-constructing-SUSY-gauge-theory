import ActualOldRawGroupedEquationReadEq432
import ActualOldCompleteRawMarkCarrier432

/-! Exact complete actual old raw mark coefficient read on a
fixed true selected flag/tag sector, including each normalized
Wilson/collar derivative and the exceptional actual K value.
Whole physical plaquette rotor curve agrees before differentiation;
no derivative of any flag/owner choice. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped Matrix BigOperators
noncomputable section
variable {n k:ℕ}[NeZero n]

theorem actualOldPlaquetteReadEq432(U V:Config n)(p:OldPlaquetteIndex n)
    (hr:∀e∈actualOldPlaquetteRead p,U e=V e):
    plaquette U p.1 p.2.1 p.2.2=plaquette V p.1 p.2.1 p.2.2:=by
  unfold plaquette
  rw [hr _ (by simp [actualOldPlaquetteRead]),hr _ (by simp [actualOldPlaquetteRead]),
    hr _ (by simp [actualOldPlaquetteRead]),hr _ (by simp [actualOldPlaquetteRead])]

theorem actualOldWilsonFactorReadEq432(β:ℝ)(p:OldPlaquetteIndex n)(U V:Config n)
    (hr:∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldWilsonFactor432 β p U=actualOldWilsonFactor432 β p V:=by
  simp [actualOldWilsonFactor432,actualOldPlaquetteReadEq432 U V p hr]

theorem actualOldCollarFactorReadEq432(p:OldPlaquetteIndex n)(U V:Config n)
    (hr:∀e∈actualOldPlaquetteRead p,U e=V e):
    actualOldCollarFactor432 p U=actualOldCollarFactor432 p V:=by
  simp [actualOldCollarFactor432,actualOldPlaquetteReadEq432 U V p hr]

theorem actualOldWilsonVelocityReadEq432(e:Link n)(a:Fin 3)(β:ℝ)
    (p:OldPlaquetteIndex n)(U V:Config n)
    (hr:∀f∈actualOldPlaquetteRead p,U f=V f):
    velocity (colorRotation e a).flow (actualOldWilsonFactor432 β p) U=
      velocity (colorRotation e a).flow (actualOldWilsonFactor432 β p) V:=by
  unfold velocity
  congr 1
  funext t
  exact actualOldWilsonFactorReadEq432 β p _ _
    (fun f hf=>actualOldRotorSameHeldRead432 U V e f a t (hr f hf))

theorem actualOldCollarVelocityReadEq432(e:Link n)(a:Fin 3)
    (p:OldPlaquetteIndex n)(U V:Config n)
    (hr:∀f∈actualOldPlaquetteRead p,U f=V f):
    velocity (colorRotation e a).flow (actualOldCollarFactor432 p) U=
      velocity (colorRotation e a).flow (actualOldCollarFactor432 p) V:=by
  unfold velocity
  congr 1
  funext t
  exact actualOldCollarFactorReadEq432 p _ _
    (fun f hf=>actualOldRotorSameHeldRead432 U V e f a t (hr f hf))

variable {D:ActualOldStartupFlagGeometry432 (n:=n)}{x:Site n}

theorem actualOldForceCarrierLocalReadEq432(e:Link n)(a:Fin 3)(β:ℝ)
    (p:OldPlaquetteIndex n)(U V:Config n)(C:ActualOldForceCarrier432 D p)
    (hr:∀f∈actualOldPlaquetteRead p,U f=V f):
    actualOldForceCarrierLocal432 (colorRotation e a) β p U C=
      actualOldForceCarrierLocal432 (colorRotation e a) β p V C:=by
  cases C with
  | wilson=>
    simp [actualOldForceCarrierLocal432,actualOldWilsonFactorReadEq432 β p U V hr,
      actualOldWilsonVelocityReadEq432 e a β p U V hr]
  | goodCollar hp=>
    simp [actualOldForceCarrierLocal432,actualOldCollarFactorReadEq432 p U V hr,
      actualOldCollarVelocityReadEq432 e a p U V hr]
  | exceptionalCollar hp=>rfl

theorem actualOldForceCarrierReplacementReadEq432(e:Link n)(a:Fin 3)
    (p:OldPlaquetteIndex n)(U V:Config n)(C:ActualOldForceCarrier432 D p)
    (hr:∀f∈actualOldPlaquetteRead p,U f=V f):
    actualOldForceCarrierReplacement432 (colorRotation e a) p U C=
      actualOldForceCarrierReplacement432 (colorRotation e a) p V C:=by
  cases C <;> simp [actualOldForceCarrierReplacement432,
    actualOldCollarVelocityReadEq432 e a p U V hr]

theorem actualOldCompleteRawMarkLocalReadEq432(β h t:ℝ)
    (U V:Config n)(α:Fin 2)(q:ActualOldCompleteRawMark432 D x k)
    (hr:∀e∈actualOldCompleteRawMarkReads432 q,U e=V e):
    actualOldCompleteRawMarkLocal432 β h t U α q=
      actualOldCompleteRawMarkLocal432 β h t V α q:=by
  cases q with
  | equation q=>exact actualOldEquationPathCoeffReadEq432 β h t U V x α q hr
  | forceForward ν a b p hp C=>
    simp [actualOldCompleteRawMarkLocal432,
      actualOldForceCarrierLocalReadEq432 (x,ν) a β p U V C hr]
  | forceBackward ν a b c p hp C=>
    have hback:U (retreat x ν,ν)=V (retreat x ν,ν):=hr _ (by simp [actualOldCompleteRawMarkReads432])
    have hrest:∀f∈actualOldPlaquetteRead p,U f=V f:=
      fun f hf=>hr f (by simp [actualOldCompleteRawMarkReads432,hf])
    simp [actualOldCompleteRawMarkLocal432,hback,
      actualOldForceCarrierLocalReadEq432 (retreat x ν,ν) c β p U V C hrest]

theorem actualOldCompleteRawMarkReplacementReadEq432
    (U V:Config n)(q:ActualOldCompleteRawMark432 D x k)
    (hr:∀e∈actualOldCompleteRawMarkReads432 q,U e=V e):
    actualOldCompleteRawMarkReplacement432 U q=actualOldCompleteRawMarkReplacement432 V q:=by
  cases q with
  | equation _=>rfl
  | forceForward ν a b p hp C=>
    exact actualOldForceCarrierReplacementReadEq432 (x,ν) a p U V C hr
  | forceBackward ν a b c p hp C=>
    exact actualOldForceCarrierReplacementReadEq432 (retreat x ν,ν) c p U V C
      (fun f hf=>hr f (by simp [actualOldCompleteRawMarkReads432,hf]))

end
end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldCompleteRawMarkLocalReadEq432
