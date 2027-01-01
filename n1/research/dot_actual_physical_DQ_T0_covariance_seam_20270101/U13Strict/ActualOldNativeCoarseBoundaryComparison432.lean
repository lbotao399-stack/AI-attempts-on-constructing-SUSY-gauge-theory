import ActualOldNativeRawSelectedPredictorMeanL1432
import ActualOldNativePhysicalIncidentGeometryUnified432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Original (10.5) exact positive stored boundary geometry.
Both negative links use inverse of the same positive stored
raw predictor. One common frame at the four true coarse vertices
telescope, then compare actual W to actual Q using true noise. -/
noncomputable section
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {m:ℕ}[NeZero m]
local notation "C"=>RegisteredFace m
local notation "B"=>RegisteredBond m

def actualOldNativeCoarseBoundaryRead432(f:C):Fin 4→B:=
  ![(f.1,orderedFaceAxis f.2 0),
    (advance f.1 (orderedFaceAxis f.2 0),orderedFaceAxis f.2 1),
    (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0),
    (f.1,orderedFaceAxis f.2 1)]

def actualOldNativeCoarseBoundaryValue432(U:Config m)(f:C)(i:Fin 4):SU2:=
  if i.val<2 then U (actualOldNativeCoarseBoundaryRead432 f i)
  else (U (actualOldNativeCoarseBoundaryRead432 f i))⁻¹

def actualOldNativeCoarseBoundaryVertex432(f:C):Fin 4→Site m:=
  ![f.1,advance f.1 (orderedFaceAxis f.2 0),
    advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1),
    advance f.1 (orderedFaceAxis f.2 1)]

theorem actualOldNativeCoarseBoundaryProduct432(U:Config m)(f:C):
    let u:=actualOldNativeCoarseBoundaryValue432 U f
    u 0*u 1*u 2*u 3=plaquetteGroup U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1):=by
  simp [actualOldNativeCoarseBoundaryValue432,actualOldNativeCoarseBoundaryRead432,plaquetteGroup]

theorem actualOldNativeCoarseBoundaryNoise432(U Q:Config m)(f:C)(i:Fin 4):
    chord (actualOldNativeCoarseBoundaryValue432 U f i*(actualOldNativeCoarseBoundaryValue432 Q f i)⁻¹)=
    chord (U (actualOldNativeCoarseBoundaryRead432 f i)*(Q (actualOldNativeCoarseBoundaryRead432 f i))⁻¹):=by
  unfold actualOldNativeCoarseBoundaryValue432
  split
  · rfl
  · exact relativeChordInv _ _

theorem actualOldNativeCoarseBoundaryRotated432(Q:Config m)(f:C)(c:Site m→SU2)(i:Fin 4):
    chord ((c (actualOldNativeCoarseBoundaryVertex432 f i))⁻¹*
      actualOldNativeCoarseBoundaryValue432 Q f i*c (actualOldNativeCoarseBoundaryVertex432 f (i+1)))=
    let e:=actualOldNativeCoarseBoundaryRead432 f i
    chord ((c e.1)⁻¹*Q e*c (advance e.1 e.2)):=by
  fin_cases i
  · simp [actualOldNativeCoarseBoundaryVertex432,actualOldNativeCoarseBoundaryValue432,actualOldNativeCoarseBoundaryRead432]
  · simp [actualOldNativeCoarseBoundaryVertex432,actualOldNativeCoarseBoundaryValue432,actualOldNativeCoarseBoundaryRead432]
  · change chord ((c (advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1)))⁻¹* (Q (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0))⁻¹*c (advance f.1 (orderedFaceAxis f.2 1)))=chord ((c (advance f.1 (orderedFaceAxis f.2 1)))⁻¹*Q (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0)*c (advance (advance f.1 (orderedFaceAxis f.2 1)) (orderedFaceAxis f.2 0)))
    rw [advance_comm]
    rw [show (c (advance (advance f.1 (orderedFaceAxis f.2 1)) (orderedFaceAxis f.2 0)))⁻¹*
        (Q (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0))⁻¹*
        c (advance f.1 (orderedFaceAxis f.2 1))=
      ((c (advance f.1 (orderedFaceAxis f.2 1)))⁻¹*
        Q (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0)*
        c (advance (advance f.1 (orderedFaceAxis f.2 1)) (orderedFaceAxis f.2 0)))⁻¹ by group,chordInv]
  · change chord ((c (advance f.1 (orderedFaceAxis f.2 1)))⁻¹*(Q (f.1,orderedFaceAxis f.2 1))⁻¹*c f.1)=chord ((c f.1)⁻¹*Q (f.1,orderedFaceAxis f.2 1)*c (advance f.1 (orderedFaceAxis f.2 1)))
    rw [show (c (advance f.1 (orderedFaceAxis f.2 1)))⁻¹*
      (Q (f.1,orderedFaceAxis f.2 1))⁻¹*c f.1=
      ((c f.1)⁻¹*Q (f.1,orderedFaceAxis f.2 1)*c (advance f.1 (orderedFaceAxis f.2 1)))⁻¹ by group,chordInv]

theorem actualOldNativeCoarseBoundaryComparison432(U Q:Config m)(f:C)(c:Site m→SU2)(P:ℝ)
    (hP:∀i:Fin 4,let e:=actualOldNativeCoarseBoundaryRead432 f i
      chord ((c e.1)⁻¹*Q e*c (advance e.1 e.2))≤P/4):
    chord (plaquetteGroup U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))≤
      P+∑i:Fin 4,chord (U (actualOldNativeCoarseBoundaryRead432 f i)*(Q (actualOldNativeCoarseBoundaryRead432 f i))⁻¹):=by
  let u:=actualOldNativeCoarseBoundaryValue432 U f
  let q:=actualOldNativeCoarseBoundaryValue432 Q f
  let v:=actualOldNativeCoarseBoundaryVertex432 f
  let a:=fun i:Fin 4=>(c (v i))⁻¹*q i*c (v (i+1))
  have ha:∀i,chord (a i)≤P/4:=fun i=>(actualOldNativeCoarseBoundaryRotated432 Q f c i).trans_le (hP i)
  have hq:chord (q 0*q 1*q 2*q 3)≤P:=by
    have he:a 0*a 1*a 2*a 3=(c (v 0))⁻¹*(q 0*q 1*q 2*q 3)*c (v 0):=by
      dsimp [a];group
    have hh:chord (a 0*a 1*a 2*a 3)≤P:=by
      linarith [nativeChordMul (a 0*a 1*a 2) (a 3),nativeChordMul (a 0*a 1) (a 2),
        nativeChordMul (a 0) (a 1),ha 0,ha 1,ha 2,ha 3]
    rw [he] at hh
    have hh0:=chordConj (q 0*q 1*q 2*q 3) (c (v 0))⁻¹
    rw [inv_inv] at hh0
    rwa [hh0] at hh
  have hrel:chord ((u 0*u 1*u 2*u 3)*(q 0*q 1*q 2*q 3)⁻¹)≤
      ∑i:Fin 4,chord (u i*(q i)⁻¹):=by
    rw [Fin.sum_univ_four]
    linarith [relativeChordMul (u 0*u 1*u 2) (u 3) (q 0*q 1*q 2) (q 3),
      relativeChordMul (u 0*u 1) (u 2) (q 0*q 1) (q 2),relativeChordMul (u 0) (u 1) (q 0) (q 1)]
  have h:=nativeChordMul ((u 0*u 1*u 2*u 3)*(q 0*q 1*q 2*q 3)⁻¹) (q 0*q 1*q 2*q 3)
  rw [show ((u 0*u 1*u 2*u 3)*(q 0*q 1*q 2*q 3)⁻¹)*(q 0*q 1*q 2*q 3)=u 0*u 1*u 2*u 3 by group] at h
  change chord (u 0*u 1*u 2*u 3)≤_ 
  have he:∑i:Fin 4,chord (u i*(q i)⁻¹)=_ :=Finset.sum_congr rfl (fun i _=>actualOldNativeCoarseBoundaryNoise432 U Q f i)
  rw [he] at hrel
  linarith [h,hq,hrel]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoundaryComparison432
