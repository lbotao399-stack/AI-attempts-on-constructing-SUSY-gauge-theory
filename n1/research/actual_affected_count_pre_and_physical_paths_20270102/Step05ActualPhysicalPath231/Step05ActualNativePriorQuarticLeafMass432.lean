import Step05ActualNativePriorQuarticNumberedLeaf432
import Step05ActualNativePriorLeadingHeteroMass432

/-! Literal C3 quartic leaf mass at common positive radius. One
degree-two original transported curvature, two degree-one; choose
the smaller actual k=2 radius before summing. Each leaf cost retains
its own ordered path length, so the inherited weighted bank pays it. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance quarticLeafMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativePriorQuarticLeafWeight432(k L:ℕ)(ρ:ℝ)(x:X)(q:Fin k→S):ℝ:=
  ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1))

theorem rawTopNativePriorQuarticLeafWeightMono432(k L:ℕ)(ρ σ:ℝ)(h:ρ≤σ)(x:X)(q:Fin k→S):
    rawTopNativePriorQuarticLeafWeight432 (M:=M) k L ρ x q≤
      rawTopNativePriorQuarticLeafWeight432 (M:=M) k L σ x q:=by
  unfold rawTopNativePriorQuarticLeafWeight432
  exact Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _) (fun t _=>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h dist_nonneg))

def rawTopNativePriorQuarticLeafPrice432(L:ℕ)(ρ:ℝ)(x:X)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j i:Fin 3)
    (q:Fin (rawTopNativePriorQuarticLeafDegree432 j i)→S):ℝ:=
  |rawTopNativePriorQuarticLeafTensor432 N x z f c j i q| *
    rawTopNativePriorQuarticLeafWeight432 (M:=M) _ L ρ x q

theorem rawTopNativePriorQuarticLeafAbsorbedMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j i:Fin 3):
    let k:=rawTopNativePriorQuarticLeafDegree432 j i
    let ρ:=rawTopNativeJetAbsorbRate432 η 2
    let B:=rawTopNativeJetTensorCap432 k (c i)*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)*
      Real.exp (η*((rawTopDirectC3Route432 z i).length:ℝ))
    (∀x:X,∑q:Fin k→S,rawTopNativePriorQuarticLeafPrice432 (M:=M) L ρ x z f c j i q≤B)∧
    (∀s:Fin k,∀q0:S,(∑x:X,∑q:Fin k→S,if q s=q0 then
      rawTopNativePriorQuarticLeafPrice432 (M:=M) L ρ x z f c j i q else 0)≤B):=by
  classical
  intro k ρ B
  have hk:k≤2:=by unfold k rawTopNativePriorQuarticLeafDegree432;split <;> omega
  let σ:=rawTopNativeJetAbsorbRate432 η k
  have hρ:ρ≤σ:=by
    unfold ρ σ rawTopNativeJetAbsorbRate432
    exact div_le_div_of_nonneg_left hη.le (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 4 (Nat.add_le_add_right hk 1))
  have h:=rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=k) (m:=M.val) L hn η hη
    (rawTopDirectC3Route432 z i) (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)
  have hMono(x:X)(q:Fin k→S):rawTopNativePriorQuarticLeafPrice432 (M:=M) L ρ x z f c j i q≤
      rawTopNativePriorQuarticLeafPrice432 (M:=M) L σ x z f c j i q:=by
    unfold rawTopNativePriorQuarticLeafPrice432
    exact mul_le_mul_of_nonneg_left (rawTopNativePriorQuarticLeafWeightMono432 k L ρ σ hρ x q) (abs_nonneg _)
  constructor
  · intro x
    exact (Finset.sum_le_sum (fun q _=>hMono x q)).trans (h.1 x)
  · intro s q0
    refine (Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun q _=>?_))).trans (h.2 s q0)
    by_cases hq:q s=q0
    · rw [if_pos hq,if_pos hq]
      exact hMono x q
    · rw [if_neg hq,if_neg hq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticLeafAbsorbedMass432
