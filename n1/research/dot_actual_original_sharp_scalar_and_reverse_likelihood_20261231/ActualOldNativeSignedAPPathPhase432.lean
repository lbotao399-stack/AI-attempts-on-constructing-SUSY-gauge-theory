import ActualOldNativeSignedAPStoredSeam432
import ActualOldSharpNativeCloverReflectPaths432

/-! Actual original OLD signed lifted path AP continuation.
For each genuine directed step use its true stored positive
predecessor; transform that same stored link by actual
signed channel and multiply its seam. Endpoint phase
telescopes over complete original ordered physical path.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldNativeSignedAPPhaseSquare432(h:ActualFirstSignedChannel432)(x:Site N.val):
    actualOldNativeSignedAPPhase432 h x*actualOldNativeSignedAPPhase432 h x=1:=by
  unfold actualOldNativeSignedAPPhase432 actualOldSignedAPLocalPhase432
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  by_cases hs:h.2 i <;> simp [hs,actualOldAPReflectionPhaseSq432]

def actualOldNativeAPStoredStep432(x:Site N.val)(s:XuGap.ActualMicroscopicRowsU01.Step):Link N.val:=
  (if s.2 then x else retreat x s.1,s.1)

def actualOldNativeAPStepSign432(x:Site N.val)(s:XuGap.ActualMicroscopicRowsU01.Step):ℂ:=
  let e:=actualOldNativeAPStoredStep432 x s
  spinSeam e.1 e.2

def actualOldNativeAPImageStepSign432(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (x:Site N.val)(s:XuGap.ActualMicroscopicRowsU01.Step):ℂ:=
  let e:=actualOldOrdinarySignedNativeStored432 cut h (actualOldNativeAPStoredStep432 x s)
  spinSeam e.1 e.2

theorem actualOldNativeAPImageStepPhase432(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (x:Site N.val)(s:XuGap.ActualMicroscopicRowsU01.Step):
    actualOldNativeAPImageStepSign432 cut h x s=
      actualOldNativeSignedAPPhase432 h x*actualOldNativeSignedAPPhase432 h (move x s)*
        actualOldNativeAPStepSign432 x s:=by
  unfold actualOldNativeAPImageStepSign432 actualOldNativeAPStepSign432
  rw [actualOldNativeSignedStoredSeam432]
  rcases s with ⟨i,b⟩
  cases b <;> simp [actualOldNativeAPStoredStep432,move,actualOldAdvanceRetreat432,mul_comm]

def actualOldNativeAPPathSign432:(Site N.val)→List XuGap.ActualMicroscopicRowsU01.Step→ℂ
  | _,[]=>1
  | x,s::p=>actualOldNativeAPStepSign432 x s*actualOldNativeAPPathSign432 (move x s) p

def actualOldNativeAPImagePathSign432(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432):
    (Site N.val)→List XuGap.ActualMicroscopicRowsU01.Step→ℂ
  | _,[]=>1
  | x,s::p=>actualOldNativeAPImageStepSign432 cut h x s*
      actualOldNativeAPImagePathSign432 cut h (move x s) p

theorem actualOldNativeAPImagePathPhase432(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (x:Site N.val)(p:List XuGap.ActualMicroscopicRowsU01.Step):
    actualOldNativeAPImagePathSign432 cut h x p=
      actualOldNativeSignedAPPhase432 h x*
        actualOldNativeSignedAPPhase432 h (XuGap.actualOldCloverEnd432 x p)*
        actualOldNativeAPPathSign432 x p:=by
  induction p generalizing x with
  | nil=>simp [actualOldNativeAPImagePathSign432,actualOldNativeAPPathSign432,
      XuGap.actualOldCloverEnd432,actualOldNativeSignedAPPhaseSquare432]
  | cons s p ih=>
    simp only [actualOldNativeAPImagePathSign432,actualOldNativeAPPathSign432,
      actualOldNativeAPImageStepPhase432,ih,XuGap.actualOldCloverEnd432]
    calc
      _=actualOldNativeSignedAPPhase432 h x*
        actualOldNativeSignedAPPhase432 h (XuGap.actualOldCloverEnd432 (move x s) p)*
        (actualOldNativeAPStepSign432 x s*actualOldNativeAPPathSign432 (move x s) p)*
        (actualOldNativeSignedAPPhase432 h (move x s)*actualOldNativeSignedAPPhase432 h (move x s)):=by ring
      _=_:=by rw [actualOldNativeSignedAPPhaseSquare432,mul_one]

end
end Step17Source.Occupied.Marked
