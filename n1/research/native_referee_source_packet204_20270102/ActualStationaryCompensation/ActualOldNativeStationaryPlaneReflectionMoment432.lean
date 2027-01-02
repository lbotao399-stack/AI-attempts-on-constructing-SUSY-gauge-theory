import ActualOrdinaryPositiveRowsSymbol432
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic
/-! Ordinary scalar quadratic plane moment under the actual four-axis
sign/permutation channel. The finite kernel checks only the literal
six positive HistFace 2 labels; no physical averaging coefficient
or numerical Hessian is fitted. The original physical H-channel
read must be identified with this action by its original source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
def actualOldNativePlaneSign432 (b:Fin 4→Bool)(I:HistTwo):ℤ:=
  ∏a∈I.val,if b a then (-1:ℤ) else 1
theorem actualOldNativePlaneSignsOrthogonal432 (I J:HistTwo):
    (∑b:Fin 4→Bool,actualOldNativePlaneSign432 b I*actualOldNativePlaneSign432 b J)=
      if I=J then (16:ℤ) else 0:=by
  revert I J
  decide
def actualOldNativePlanePermutation432 (p:Equiv.Perm (Fin 4))(I:HistTwo):HistTwo:=
  ⟨I.val.map p.toEmbedding,by simp [I.property]⟩
theorem actualOldNativePlanePermutationCount432 (I J:HistTwo):
    (∑p:Equiv.Perm (Fin 4),if actualOldNativePlanePermutation432 p I=J then (1:ℕ) else 0)=4:=by
  revert I J
  decide
def actualOldNativePlaneReflectionAverage432 (T:HistTwo→HistTwo→ℝ)(I J:HistTwo):ℝ:=
  (1/16:ℝ)*∑b:Fin 4→Bool,(actualOldNativePlaneSign432 b I:ℝ)*
    (actualOldNativePlaneSign432 b J:ℝ)*T I J
theorem actualOldNativePlaneReflectionAverageDiagonal432(T:HistTwo→HistTwo→ℝ)(I J:HistTwo):
    actualOldNativePlaneReflectionAverage432 T I J=if I=J then T I I else 0:=by
  have h:=congrArg (fun x:ℤ=>(x:ℝ)) (actualOldNativePlaneSignsOrthogonal432 I J)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_ofNat,Int.cast_zero] at h
  unfold actualOldNativePlaneReflectionAverage432
  rw [←Finset.sum_mul,h]
  by_cases he:I=J
  · subst J; simp
  · simp [he]
/-- Equal diagonal moment for the permutation average follows from
the actual finite channel count four, not a scalar fit. The sign
average was evaluated before this permutation average. -/
def actualOldNativePlaneChannelAverage432(T:HistTwo→HistTwo→ℝ)(I J:HistTwo):ℝ:=
  (1/24:ℝ)*∑p:Equiv.Perm (Fin 4),
    actualOldNativePlaneReflectionAverage432 T (actualOldNativePlanePermutation432 p I)
      (actualOldNativePlanePermutation432 p J)
theorem actualOldNativePlanePermutationInjective432(p:Equiv.Perm (Fin 4)):
    Function.Injective (actualOldNativePlanePermutation432 p):=by
  intro I J h
  apply Subtype.ext
  have hh:=congrArg Subtype.val h
  exact Finset.map_injective p.toEmbedding hh
theorem actualOldNativePlaneChannelAverageCommon432(T:HistTwo→HistTwo→ℝ)(I J:HistTwo):
    actualOldNativePlaneChannelAverage432 T I J=if I=J then
      (1/6:ℝ)*∑K:HistTwo,T K K else 0:=by
  unfold actualOldNativePlaneChannelAverage432
  simp_rw [actualOldNativePlaneReflectionAverageDiagonal432]
  by_cases he:I=J
  · subst J
    simp only [if_true]
    have hin(p:Equiv.Perm (Fin 4)):
        T (actualOldNativePlanePermutation432 p I) (actualOldNativePlanePermutation432 p I)=
          ∑K:HistTwo,if actualOldNativePlanePermutation432 p I=K then T K K else 0:=by simp
    simp_rw [hin]
    rw [Finset.sum_comm]
    have hcnt(K:HistTwo): (∑p:Equiv.Perm (Fin 4),
        if actualOldNativePlanePermutation432 p I=K then (T K K:ℝ) else 0)=4*T K K:=by
      have hh:=congrArg (fun z:ℕ=>(z:ℝ)) (actualOldNativePlanePermutationCount432 I K)
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat] at hh
      rw [←hh,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      split <;> simp
    simp_rw [hcnt]
    rw [←Finset.mul_sum]
    ring
  · have hp(p:Equiv.Perm (Fin 4)):
      actualOldNativePlanePermutation432 p I≠actualOldNativePlanePermutation432 p J:=
        fun h=>he (actualOldNativePlanePermutationInjective432 p h)
    simp [hp,he]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePlaneSignsOrthogonal432
#print axioms Step17Source.Occupied.Marked.actualOldNativePlanePermutationCount432
#print axioms Step17Source.Occupied.Marked.actualOldNativePlaneChannelAverageCommon432
