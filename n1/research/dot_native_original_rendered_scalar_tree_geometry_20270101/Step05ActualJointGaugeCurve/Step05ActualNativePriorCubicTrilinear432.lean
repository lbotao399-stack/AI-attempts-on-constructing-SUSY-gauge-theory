import Step05ActualNativePriorUnified432
import Step05ActualNativeFineLinear432

/-! The inherited original C3 leading term is genuinely trilinear
in its three numbered physical curvature leaves. All relative lifts
and colors retained, actual first transported face equals curl at its
true endpoint, and absolute original bank mass pays the finite-field
read without any path-length growth at degree one. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance priorCubicN : NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val

def rawTopNativePriorCubicCross432(bank:RawTopDirectC3Bank432)(A:Fin 3→V):ℝ:=
  ∑x:Site N.val,∑'z:Fin 2→LiftVector,
    ∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
      bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1

theorem rawTopNativePriorCubicDiagonal432(bank:RawTopDirectC3Bank432)(A:V):
    rawTopNativePriorCubicCross432 N bank (fun _=>A)=rawTopDirectC3ChannelLeading432 N bank A:=rfl

theorem rawTopNativePriorCubicLeafBound432(A:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3):
    |rawTopDirectC3Leaf432 N A x z f c i 1|≤
      ∑y:Site N.val,∑v:HistTwo,∑d:Fin 3,|rawTopOrdinaryPhysicalFineTaylorF432 N A (y,v,d) 1|:=by
  unfold rawTopDirectC3Leaf432 rawTopOrdinaryPhysicalFineTaylorF432
  rw [rawTopPhysicalCovFaceCoeffOne432]
  let y:=endSigned x (rawTopDirectC3Route432 z i)
  rw [←rawTopPhysicalFaceCoeffOne432 A y]
  let F:=fun (y:Site N.val)(v:HistTwo)(d:Fin 3)=>|rawTopOrdinaryPhysicalFineTaylorF432 N A (y,v,d) 1|
  change F y (f i) (c i)≤∑y:Site N.val,∑v:HistTwo,∑d:Fin 3,F y v d
  calc
    _≤∑d:Fin 3,F y (f i) d:=Finset.single_le_sum (f:=fun d=>F y (f i) d) (fun d _=>abs_nonneg _) (Finset.mem_univ (c i))
    _≤∑v:HistTwo,∑d:Fin 3,F y v d:=Finset.single_le_sum (f:=fun v=>∑d:Fin 3,F y v d) (fun v _=>Finset.sum_nonneg (fun d _=>abs_nonneg _)) (Finset.mem_univ (f i))
    _≤_:=Finset.single_le_sum (f:=fun y=>∑v:HistTwo,∑d:Fin 3,F y v d) (fun y _=>Finset.sum_nonneg (fun v _=>Finset.sum_nonneg (fun d _=>abs_nonneg _))) (Finset.mem_univ y)

theorem rawTopNativePriorCubicCrossAbs432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))
    (A:Fin 3→V)(x:Site N.val)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    Summable (fun z:Fin 2→LiftVector=>|bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1|):=by
  let B:=fun i:Fin 3=>∑y:Site N.val,∑v:HistTwo,∑d:Fin 3,|rawTopOrdinaryPhysicalFineTaylorF432 N (A i) (y,v,d) 1|
  have hB(i:Fin 3):0≤B i:=by dsimp [B];positivity
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ ((hAbs f c).mul_right (∏i:Fin 3,B i))
  intro z
  rw [abs_mul,Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact Finset.prod_le_prod (fun i _=>abs_nonneg _) (fun i _=>rawTopNativePriorCubicLeafBound432 N (A i) x z f c i)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicCrossAbs432
