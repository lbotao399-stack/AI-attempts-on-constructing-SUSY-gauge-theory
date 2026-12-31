import ActualOldPhysicalForceTwoCarrierRoster432
import ActualOldForceCarrierPhysicalAlong432

/-! Literal actual original complete fixed-threshold old E2 force
carrier source. All analytic receipts in the two-carrier identity
are discharged for the actual normalized physical collar and
the actual raw startup flags. The mark never reselects those
flags under the physical continuous rotor derivative. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators
noncomputable section
variable {n k:ℕ}[NeZero n]

theorem actualOldPhysicalForceTwoCarrierLiteral432
    (β h t0 t:ℝ)(ht:0≤t0)(hs:t0<1/240)(r:ℕ)
    (U:Config n)(x:Site n)(α:Fin 2)(i:ActualOldPhysicalForceLabel432 x):
    let D:=actualOldStartupFlagGeometry432 t0 U r
    (∑c:Bool,(actualOldCompleteRawMarkLocal432 β h t U α
        (actualOldPhysicalForceMark432 (k:=k) D x i c)*
      actualOldPhysicalForceCheck432 D x β U i c) •
        letters ((actualOldCompleteRawMarkWord432
          (actualOldPhysicalForceMark432 (k:=k) D x i c)).map axis))=
      actualOldE2RawMarkTerm β h t U x α (actualOldPhysicalForceNativeIndex432 x i):=by
  intro D
  apply actualOldPhysicalForceTwoCarrierExact432
  · intro R p
    exact actualOldWilsonAlong432 R β p U
  · intro R p
    exact actualOldCollarAlong432 R p U
  · intro p hn
    exact actualOldUntouchedCollarNonzero432 t0 ht hs U p hn

end
end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldPhysicalForceTwoCarrierLiteral432
