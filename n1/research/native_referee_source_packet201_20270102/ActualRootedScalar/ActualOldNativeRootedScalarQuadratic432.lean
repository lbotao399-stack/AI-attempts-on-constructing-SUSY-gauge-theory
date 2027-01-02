import ActualOldOrdinaryStationaryRootedHits432
import Mathlib.Tactic
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
/-- Exact finite original scalar tensor in two distinguishable link slots,
with the scalar root held fixed.  No change of stationary coordinates. -/
def actualOldNativeScalarTensorEval432 (T:Link N→Link N→ℝ)(A C:Cochain N):ℝ :=
  ∑ e:Link N, ∑ f:Link N, T e f * A e * C f

theorem actualOldNativeScalarTensorLeftAdd432(T:Link N→Link N→ℝ)(A C D:Cochain N):
    actualOldNativeScalarTensorEval432 T (A+C) D =
      actualOldNativeScalarTensorEval432 T A D+actualOldNativeScalarTensorEval432 T C D := by
  simp only [actualOldNativeScalarTensorEval432,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem actualOldNativeScalarTensorRightAdd432(T:Link N→Link N→ℝ)(A C D:Cochain N):
    actualOldNativeScalarTensorEval432 T A (C+D) =
      actualOldNativeScalarTensorEval432 T A C+actualOldNativeScalarTensorEval432 T A D := by
  simp only [actualOldNativeScalarTensorEval432,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem actualOldNativeScalarTensorLeftSub432(T:Link N→Link N→ℝ)(A C D:Cochain N):
    actualOldNativeScalarTensorEval432 T (A-C) D =
      actualOldNativeScalarTensorEval432 T A D-actualOldNativeScalarTensorEval432 T C D := by
  simp only [actualOldNativeScalarTensorEval432,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem actualOldNativeScalarTensorRightSub432(T:Link N→Link N→ℝ)(A C D:Cochain N):
    actualOldNativeScalarTensorEval432 T A (C-D) =
      actualOldNativeScalarTensorEval432 T A C-actualOldNativeScalarTensorEval432 T A D := by
  simp only [actualOldNativeScalarTensorEval432,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem actualOldNativeScalarTensorSymm432(T:Link N→Link N→ℝ)
    (hSymm:∀e f,T e f=T f e)(A C:Cochain N):
    actualOldNativeScalarTensorEval432 T A C=actualOldNativeScalarTensorEval432 T C A := by
  unfold actualOldNativeScalarTensorEval432
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro e _
  rw [hSymm e f]
  ring

/-- For the exact symmetric stationary homogeneous quadratic coefficient,
gauge invariance of the quadratic polynomial implies gradient annihilation
in BOTH slots by polarization; one must not take this as an independent
assumption on the numerical tensor. -/
theorem actualOldNativeScalarTensorGradient432(T:Link N→Link N→ℝ)
    (hSymm:∀e f,T e f=T f e)
    (hInv:∀(A:Cochain N)(φ:Site N→ℝ),
      actualOldNativeScalarTensorEval432 T (A+gradient φ) (A+gradient φ)=
      actualOldNativeScalarTensorEval432 T A A)
    (A:Cochain N)(φ:Site N→ℝ):
    actualOldNativeScalarTensorEval432 T A (gradient φ)=0 ∧
      actualOldNativeScalarTensorEval432 T (gradient φ) A=0 := by
  have hi := hInv A φ
  rw [actualOldNativeScalarTensorLeftAdd432,
    actualOldNativeScalarTensorRightAdd432,actualOldNativeScalarTensorRightAdd432] at hi
  have hz:=hInv 0 φ
  have hz0:actualOldNativeScalarTensorEval432 T 0 0=0:=by
    simp [actualOldNativeScalarTensorEval432]
  rw [zero_add,hz0] at hz
  have hs:=actualOldNativeScalarTensorSymm432 T hSymm A (gradient φ)
  constructor <;> linarith

/-- Actual original oriented winding and signed elementary-face occurrences.
Both use the true fixed root and literal ordered shortest route. -/
def actualOldNativeRootedScalarSlot432(b:Fin 4→Bool)(x:Site N)(A:Cochain N)(e:Link N):ℝ:=
  sumSigned A x (actualOldOrdinaryStationaryWroute432 b x e)+
  ((actualOldOrdinaryStationaryRootHits432 b x e).map
    (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum

theorem actualOldNativeRootedScalarSlotEq432(b:Fin 4→Bool)(x:Site N)(A:Cochain N):
    actualOldNativeRootedScalarSlot432 b x A =
    A - gradient (fun v =>sumSigned A x (actualOldOrdinaryStationaryShortestRoute432 b x v)) := by
  funext e
  exact (actualOldOrdinaryStationaryRootHitsEval432 b x e A).symm

/-- Literal degree-two rooted scalar reconstruction, including BOTH winding
and face lists in each slot, from the actual gauge-invariant symmetric
Hessian. No absolute value or loss of incidence sign until after matching. -/
theorem actualOldNativeRootedScalarQuadratic432(T:Link N→Link N→ℝ)
    (hSymm:∀e f,T e f=T f e)
    (hInv:∀(A:Cochain N)(φ:Site N→ℝ),
      actualOldNativeScalarTensorEval432 T (A+gradient φ) (A+gradient φ)=
      actualOldNativeScalarTensorEval432 T A A)
    (b:Fin 4→Bool)(x:Site N)(A C:Cochain N):
    actualOldNativeScalarTensorEval432 T (actualOldNativeRootedScalarSlot432 b x A)
      (actualOldNativeRootedScalarSlot432 b x C)=actualOldNativeScalarTensorEval432 T A C := by
  rw [actualOldNativeRootedScalarSlotEq432,actualOldNativeRootedScalarSlotEq432]
  rw [actualOldNativeScalarTensorLeftSub432]
  rw [actualOldNativeScalarTensorRightSub432,actualOldNativeScalarTensorRightSub432]
  simp only [(actualOldNativeScalarTensorGradient432 T hSymm hInv A _).1,
    (actualOldNativeScalarTensorGradient432 T hSymm hInv C _).2,
    (actualOldNativeScalarTensorGradient432 T hSymm hInv (gradient _) _).1,sub_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarTensorGradient432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedScalarSlotEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedScalarQuadratic432
