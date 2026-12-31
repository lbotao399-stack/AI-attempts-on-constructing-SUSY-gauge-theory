import ActualFlagshipBareDirectPhysicalPair432

/-! Actual literal flagship positive-column input: direct signed
physical rows are exactly the real restriction of the complex
physical direct mesh source, including both raw and ell roles. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBareDirectPhysicalRealRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)(h:ActualOrdinaryStationaryChannel)
    (x:Paper.Lattice N)(r:HistDoubledTwo)(c:Fin 3):
    actualFlagshipBareComplexDirectRow432 steps row
      (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) h
      (fun a=>(v (.inl a):ℂ)) x r c=
    (actualFlagshipBareJointPositiveRow432 steps step row data cutF read v
      (.inl (h,match r with | .inl f=>.inl (x,f,c) | .inr f=>.inr (x,f,c))):ℂ):=by
  let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A:FirstStationaryPotential N:=fun a=>v (.inl a)
  have hA:actualOrdinaryComplexSignedPotential432 center h (fun a=>(A a:ℂ))=
      fun a=>(actualOrdinarySignedPotential center h A a:ℂ):=by
    funext a
    exact actualOrdinaryComplexSignedReal432 center h A a
  have hF:actualOrdinaryComplexF1432 (fun a=>(actualOrdinarySignedPotential center h A a:ℂ))=
      fun e=>(actualOrdinaryStationaryF1 (actualOrdinarySignedPotential center h A) e:ℂ):=by
    funext e
    exact actualOrdinaryComplexF1RealRead432 _ e
  unfold actualFlagshipBareComplexDirectRow432
  change (actualOrdinaryStationaryChannelScale:ℂ)*
    (match r with
      | .inl f=>(Real.sqrt row.cdfine:ℂ)*actualOrdinaryComplexF1432
        (actualOrdinaryComplexSignedPotential432 center h (fun a=>(A a:ℂ))) (x,f,c)
      | .inr f=>actualFlagshipBareComplexEll0432 steps row (actualOrdinaryComplexF1432
        (actualOrdinaryComplexSignedPotential432 center h (fun a=>(A a:ℂ)))) (x,f,c))=_
  rw [hA,hF]
  cases r with
  | inl f=>simp [actualFlagshipBareJointPositiveRow432,center,A,mul_assoc]
  | inr f=>
    rw [actualFlagshipBareComplexEll0Real432]
    simp [actualFlagshipBareJointPositiveRow432,center,A]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareDirectPhysicalRealRead432
