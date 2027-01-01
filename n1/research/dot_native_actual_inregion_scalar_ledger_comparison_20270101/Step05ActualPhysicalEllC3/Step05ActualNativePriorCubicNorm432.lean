import Step05ActualNativePriorCubicTrilinearAdd432
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual original inherited C3 leading field is a continuous
trilinear diagonal. Its operator norm is bounded by absolute
old3 bank mass and the literal four-link curl. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance priorCubicContinuousN : NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val

theorem rawTopNativePriorCubicLeafNorm432(A:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3):
    ‖rawTopDirectC3Leaf432 N A x z f c i 1‖≤4*‖A‖:=by
  unfold rawTopDirectC3Leaf432
  rw [rawTopPhysicalCovFaceCoeffOne432]
  unfold curl
  have hi(e:Link N.val):|A e (c i)|≤‖A‖:=by
    have h:|A e (c i)|≤‖A e‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A e) (c i)
    exact h.trans (norm_le_pi_norm A e)
  rw [Real.norm_eq_abs]
  -- Each stored signed curl term is bounded by the same actual sup norm.
  have hs1:=hi (endSigned x (rawTopDirectC3Route432 z i),orderedFaceAxis (f i) 0)
  have hs2:=hi (advance (endSigned x (rawTopDirectC3Route432 z i)) (orderedFaceAxis (f i) 0),orderedFaceAxis (f i) 1)
  have hs3:=hi (advance (endSigned x (rawTopDirectC3Route432 z i)) (orderedFaceAxis (f i) 1),orderedFaceAxis (f i) 0)
  have hs4:=hi (endSigned x (rawTopDirectC3Route432 z i),orderedFaceAxis (f i) 1)
  rw [abs_le] at hs1 hs2 hs3 hs4 ⊢
  constructor <;> linarith

def rawTopNativePriorCubicBankMass432(bank:RawTopDirectC3Bank432):ℝ:=
  ∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,∑'z:Fin 2→LiftVector,|bank z f c|

theorem rawTopNativePriorCubicCrossNorm432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))(A:Fin 3→V):
    ‖rawTopNativePriorCubicCross432 N bank A‖≤
      ((Fintype.card (Site N.val):ℝ)*64*rawTopNativePriorCubicBankMass432 bank)*∏i:Fin 3,‖A i‖:=by
  let P:=∏i:Fin 3,4*‖A i‖
  have hp:0≤P:=by dsimp [P];positivity
  let C:=rawTopNativePriorCubicBankMass432 bank
  have hterm(x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    |bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1|≤|bank z f c| *P:=by
    rw [abs_mul,Finset.abs_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact Finset.prod_le_prod (fun i _=>abs_nonneg _) (fun i _=>by simpa [Real.norm_eq_abs] using rawTopNativePriorCubicLeafNorm432 N (A i) x z f c i)
  have hrow(x:Site N.val):|∑'z:Fin 2→LiftVector,∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
      bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1|≤C*P:=by
    have hs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c| *P):=fun f c=>(hAbs f c).mul_right P
    have hread:∀z:Fin 2→LiftVector,|∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1|≤
      ∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,|bank z f c| *P:=by
      intro z
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro f _
      apply (Finset.abs_sum_le_sum_abs ..).trans
      exact Finset.sum_le_sum fun c _=>hterm x z f c
    have hsum:Summable (fun z:Fin 2→LiftVector=>∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,|bank z f c| *P):=
      (hasSum_sum (s:=Finset.univ) (fun f _=>(hasSum_sum (s:=Finset.univ) (fun c _=>(hs f c).hasSum)))).summable
    have ha:Summable (fun z:Fin 2→LiftVector=>|∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1|):=
      Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hread hsum
    have hnorm:Summable (fun z:Fin 2→LiftVector=>‖∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
        bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1‖):=by
      simpa only [Real.norm_eq_abs] using ha
    have hT:=norm_tsum_le_tsum_norm hnorm
    rw [Real.norm_eq_abs] at hT
    simp only [Real.norm_eq_abs] at hT
    exact hT.trans ((ha.tsum_le_tsum hread hsum).trans_eq (by
      rw [Summable.tsum_finsetSum (fun f _=>(hasSum_sum (s:=Finset.univ) (fun c _=>(hs f c).hasSum)).summable)]
      simp_rw [Summable.tsum_finsetSum (fun c _=>hs _ c),tsum_mul_right,←Finset.sum_mul]
      rfl))
  rw [Real.norm_eq_abs,rawTopNativePriorCubicCross432]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (fun x _=>hrow x)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  dsimp [P,C]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicCrossNorm432
