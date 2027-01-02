import ActualOldOrdinaryOriginalBandTailGrouped432
import ActualOldOrdinaryOriginalGroupedDegreeSplit432
import ActualOldOrdinaryOriginalGroupedIdentityMass432
import ActualOldOrdinaryOriginalGroupedLinear432
/-! The genuinely original band projection compiled as
(1 + A * sum_{k≥0} c_k E^k)/2. For positive grouped mass,
the identity contributes zero and the degree-zero term is
exactly the grouped transport half; positive degrees are
the exact previous tail, retaining all labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

theorem actualOldOrdinaryOriginalGroupedProjectionEntrySplit432(N M:ℕ)
    (steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cut:Fin 4→ZMod M)(η K:ℝ)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (site:ActualOldOrdinaryOriginalNativeSpin432 M→Fin 4→ZMod N)(Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(i j:ActualOldOrdinaryOriginalNativeSpin432 M)(c e:Fin 3):
    let P:=actualOldOrdinaryOriginalBandProjectionBank432 M steps U cut η K readC stride a
    let F:=actualOldOrdinaryOriginalBandProjectionBank432 M steps (fun _=>1) cut η K readC stride a
    let hP:=actualOldOrdinaryOriginalBandProjectionShape432 M steps U (fun _=>1) cut η K readC stride a
    let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
    let A':=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
    let hA:=actualOldOrdinaryOriginalBandTransportShape432 M steps U (fun _=>1) cut readC stride a
    let T:=actualOldOrdinaryOriginalBandTailBank432 M steps U cut η K readC stride a
    let T':=actualOldOrdinaryOriginalBandTailBank432 M steps (fun _=>1) cut η K readC stride a
    let hT:=actualOldOrdinaryOriginalBandTailShape432 M steps U (fun _=>1) cut η K readC stride a
    let GP:=actualOldOrdinaryOriginalGroupedEnd432 N P F hP.equiv site Vcolumn readF a
    let GA:=actualOldOrdinaryOriginalGroupedEnd432 N A A' hA.equiv site Vcolumn readF a
    let GT:=actualOldOrdinaryOriginalGroupedEnd432 N T T' hT.equiv site Vcolumn readF a
    GP.positiveEntryMass i j c e=ENNReal.ofReal ‖(1/2:ℂ)‖*GA.positiveEntryMass i j c e+GT.positiveEntryMass i j c e:=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
  let A':=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
  let hA:=actualOldOrdinaryOriginalBandTransportShape432 M steps U (fun _=>1) cut readC stride a
  let E:=actualOldOrdinaryOriginalBandErrorBank432 M steps U cut η K readC stride a
  let E':=actualOldOrdinaryOriginalBandErrorBank432 M steps (fun _=>1) cut η K readC stride a
  let hE:=actualOldOrdinaryOriginalBandErrorShape432 M steps U (fun _=>1) cut η K readC stride a
  let b:=actualOldOrdinaryOriginalBandBinomial432
  let O:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 M) (ActualOldOrdinaryOriginalNativeSpin432 M) Read:=ActualCountableColorPath.one
  let C:=A.mul (ActualCountableColorPath.series b E.pow)
  let C':=A'.mul (ActualCountableColorPath.series b E'.pow)
  let hC:=hA.mul (ActualOldOrdinaryOriginalShape432.series hE.pow b b)
  let hO:=ActualOldOrdinaryOriginalShape432.refl O
  let G n:=actualOldOrdinaryOriginalGroupedEnd432 N ((A.mul ((E.pow n).scale (b n))).scale (1/2))
    ((A'.mul ((E'.pow n).scale (b n))).scale (1/2))
    ((hA.mul ((hE.pow n).scale (b n) (b n))).scale (1/2) (1/2)).equiv site Vcolumn readF a
  have hSum: (actualOldOrdinaryOriginalGroupedEnd432 N (C.scale (1/2)) (C'.scale (1/2))
      (hC.scale (1/2) (1/2)).equiv site Vcolumn readF a).positiveEntryMass i j c e=
      ∑'n:ℕ,(G n).positiveEntryMass i j c e:=
    actualOldOrdinaryOriginalGroupedMulSeriesMass432 N A A' E.pow E'.pow hA hE.pow b (1/2) site Vcolumn readF a i j c e
  have hTail:=actualOldOrdinaryOriginalGroupedMulSeriesMass432 N A A' (fun n=>E.pow (n+1)) (fun n=>E'.pow (n+1)) hA
    (fun n=>hE.pow (n+1)) (fun n=>b (n+1)) (1/2) site Vcolumn readF a i j c e
  have hZero:b 0=1:=by simp [b,actualOldOrdinaryOriginalBandBinomial432]
  have hFirst:(G 0).positiveEntryMass i j c e=ENNReal.ofReal ‖(1/2:ℂ)‖*
      (actualOldOrdinaryOriginalGroupedEnd432 N A A' hA.equiv site Vcolumn readF a).positiveEntryMass i j c e:=by
    dsimp [G]
    rw [show b 0=1 from hZero]
    -- degree zero is the genuine right unit, with the scalar 1.
    change (actualOldOrdinaryOriginalGroupedEnd432 N ((A.mul (O.scale 1)).scale (1/2)) ((A'.mul (O.scale 1)).scale (1/2)) ((hA.mul (hO.scale 1 1)).scale (1/2) (1/2)).equiv site Vcolumn readF a).positiveEntryMass i j c e=_
    have hG:(actualOldOrdinaryOriginalGroupedEnd432 N ((A.mul (O.scale 1)).scale (1/2)) ((A'.mul (O.scale 1)).scale (1/2))
      ((hA.mul (hO.scale 1 1)).scale (1/2) (1/2)).equiv site Vcolumn readF a).positiveEntryMass i j c e=
      (actualOldOrdinaryOriginalGroupedEnd432 N ((A.mul O).scale (1/2)) ((A'.mul O).scale (1/2))
      ((hA.mul hO).scale (1/2) (1/2)).equiv site Vcolumn readF a).positiveEntryMass i j c e:=by
      unfold ActualCountableColorPath.positiveEntryMass
      apply tsum_congr
      intro p
      change (A.mul O).Path i j at p
      simp only [ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalGroupedEnd432,
        ActualCountableColorPath.scale,ActualCountableColorPath.mul,ActualOldOrdinaryOriginalShape432.scale,
        ActualOldOrdinaryOriginalShape432.mul,actualOldOrdinaryOriginalProductShape432,one_smul]
    rw [hG,actualOldOrdinaryOriginalGroupedScaleMass432]
    congr 1
    exact actualOldOrdinaryOriginalGroupedRightOneMass432 N A A' hA site Vcolumn readF a i j c e
  change (actualOldOrdinaryOriginalGroupedEnd432 N ((O.add C).scale (1/2)) ((O.add C').scale (1/2))
    ((hO.add hC).scale (1/2) (1/2)).equiv site Vcolumn readF a).positiveEntryMass i j c e=_
  rw [actualOldOrdinaryOriginalGroupedScaleMass432,actualOldOrdinaryOriginalGroupedAddMass432]
  rw [actualOldOrdinaryOriginalGroupedOneZero432,zero_add,←actualOldOrdinaryOriginalGroupedScaleMass432,hSum]
  rw [tsum_eq_zero_add' ENNReal.summable,hFirst]
  congr 1
  exact hTail.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProjectionEntrySplit432
