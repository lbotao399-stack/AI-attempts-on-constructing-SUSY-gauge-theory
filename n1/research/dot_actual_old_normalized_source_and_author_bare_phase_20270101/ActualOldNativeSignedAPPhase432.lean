import B7ActualOldOrdinarySharedReferenceTable432
import ActualOldSignedPhysicalOrientedAnchor432

/-! Exact physical all-four-AP signed reflection seam correction
in the original native coordinates. The phase is one at native
coordinate 0 and minus on every other coordinate of a reversed
axis. Separate from physical raw gauge value. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldAPCoordinateSign432(x:ZMod n):ℂ:=if x=-1 then -1 else 1

def actualOldAPReflectionPhase432(x:ZMod n):ℂ:=if x=0 then 1 else -1

theorem actualOldAPReflectionPhaseSq432(x:ZMod n):
    actualOldAPReflectionPhase432 x*actualOldAPReflectionPhase432 x=1:=by
  unfold actualOldAPReflectionPhase432
  split <;> norm_num

/-- The reversed stored positive predecessor is −x−1.
Its AP seam sign is exactly the original sign times the
two actual endpoint phases, including wrap. -/
theorem actualOldAPReflectionSeam432(x:ZMod n):
    actualOldAPCoordinateSign432 (-x-1)=
      actualOldAPReflectionPhase432 x*actualOldAPReflectionPhase432 (x+1)*
        actualOldAPCoordinateSign432 x:=by
  have h1:(-x-1=-1)↔x=0:=by
    constructor
    · intro h
      calc
        x= -(-x-1)-1:=by abel
        _=0:=by rw [h]; abel
    · intro h; rw [h]; abel
  have h2:(x+1=0)↔x=-1:=by
    constructor
    · intro h
      calc x=(x+1)-1:=by abel
           _= -1:=by rw [h]; abel
    · intro h; rw [h]; abel
  unfold actualOldAPCoordinateSign432 actualOldAPReflectionPhase432
  rw [if_congr h1 rfl rfl,if_congr h2 rfl rfl]
  by_cases hx:x=0 <;> by_cases hy:x=-1 <;> simp [hx,hy]

def actualOldSignedAPLocalPhase432(eps:Fin 4→Bool)(x:Fin 4→ZMod n):ℂ:=
  ∏i:Fin 4,if eps i then 1 else actualOldAPReflectionPhase432 (x i)

def actualOldAPCoordinateAdvance432(x:Fin 4→ZMod n)(i:Fin 4):Fin 4→ZMod n:=
  fun j=>x j+if j=i then 1 else 0

theorem actualOldSignedAPLocalPhaseEdge432(eps:Fin 4→Bool)(x:Fin 4→ZMod n)(i:Fin 4):
    actualOldSignedAPLocalPhase432 eps x*
      actualOldSignedAPLocalPhase432 eps (actualOldAPCoordinateAdvance432 x i)=
      if eps i then 1 else
        actualOldAPReflectionPhase432 (x i)*actualOldAPReflectionPhase432 (x i+1):=by
  unfold actualOldSignedAPLocalPhase432
  rw [←Finset.prod_mul_distrib,Finset.prod_eq_single i]
  · by_cases h:eps i <;> simp [h,actualOldAPCoordinateAdvance432]
  · intro j _ hj
    by_cases h:eps j <;>
      simp [h,actualOldAPCoordinateAdvance432,hj,actualOldAPReflectionPhaseSq432]
  · simp

/-- Exact native all-axis phase correction. Permuting axes
does not alter the coordinate AP character because all four
have the SAME seam. The image sign on one reversed direction
uses the physical predecessor. -/
theorem actualOldSignedAPCoordinateEdge432(eps:Fin 4→Bool)(x:Fin 4→ZMod n)(i:Fin 4):
    actualOldAPCoordinateSign432 (if eps i then x i else -(x i)-1)=
      actualOldSignedAPLocalPhase432 eps x*
       actualOldSignedAPLocalPhase432 eps (actualOldAPCoordinateAdvance432 x i)*
        actualOldAPCoordinateSign432 (x i):=by
  rw [actualOldSignedAPLocalPhaseEdge432]
  by_cases h:eps i
  · simp [h]
  · simpa [h] using actualOldAPReflectionSeam432 (x i)

end
end Step17Source.Occupied.Marked
