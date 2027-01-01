import ActualOldNativeT0DrawL1Cap432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap
open scoped BigOperators
theorem actualOldNativeDrawL1CapPositive432 {I:Type}[Fintype I]
    (L J:ℕ)(hL:0<L)(hJ:0<J)
    (m:ActualFirstVariableOffsetChoice L J→I)
    (lift:I→Fin 4→ℤ)
    (hLift:∀d,lift (m d)=actualFirstVariableOffset L J d)
    (f:I→ℝ)(hf:∀i,0≤f i):
    ∑d:ActualFirstVariableOffsetChoice L J,actualOldUniformReference432 _ d*f (m d)≤
      ((L:ℝ)^4)⁻¹*∑i:I,f i:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hJ.ne'
  exact actualOldNativeDrawL1Cap432 L k hL m lift hLift f hf
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDrawL1CapPositive432
