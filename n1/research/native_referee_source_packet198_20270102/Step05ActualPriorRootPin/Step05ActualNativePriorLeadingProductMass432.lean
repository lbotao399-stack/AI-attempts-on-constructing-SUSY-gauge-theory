import Step05ActualNativePriorLeadingWordCore432
import Step05ActualNativePhysicalJetPolarPrice432
import Step05ActualNativeTensorPinnedSubstitution432

/-! Genuine before-period rooted and one-numbered-slot pinned mass
of inherited leading curvature monomials. Each actual leaf receives
its own physical root price, and the pinned leaf uses its literal
pinned-root count; repeated slots remain independent in products. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance priorMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativePriorLeafPrice432(L:ℕ)(ρ:ℝ)(x:X)(p:List Step)(i j:Fin 4)(c:Fin 3)(q:S):ℝ:=
  |rawTopNativePriorLeadingLeafTensor432 N x p i j c q| *
    Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L q.1.1))

theorem rawTopNativePriorLeadingProductRootCap432{r:ℕ}
    (L:ℕ)(ρ:ℝ)(x:X)(p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3)
    (B:Fin r→ℝ)
    (hB:∀t,∑q:S,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) q≤B t):
    ∑q:Fin r→S,∏t:Fin r,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) (q t)≤∏t:Fin r,B t:=by
  classical
  rw [←Fintype.prod_sum]
  apply Finset.prod_le_prod
  · intro t _
    exact Finset.sum_nonneg fun q _=>by unfold rawTopNativePriorLeafPrice432;positivity
  · intro t _
    exact hB t

theorem rawTopNativePriorLeadingProductPinnedCap432{r:ℕ}
    (L:ℕ)(ρ:ℝ)(p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3)
    (B:ℝ)(hB:0≤B)(s:Fin r)(q0:S)(A:ℝ)
    (hRoot:∀x t,∑q:S,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) q≤B)
    (hPin:∑x:X,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p s) (i s) (j s) (c s) q0≤A):
    (∑x:X,∑q:Fin r→S,if q s=q0 then
      (∏t:Fin r,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) (q t)) else 0)≤
      A*B^(r-1):=by
  classical
  calc
    _≤∑x:X,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p s) (i s) (j s) (c s) q0*B^(r-1):=by
      apply Finset.sum_le_sum
      intro x _
      exact rawTopNativePinnedProductSum432 s q0
        (fun t q=>rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) q)
        B hB (fun _ _=>by unfold rawTopNativePriorLeafPrice432;positivity) (hRoot x)
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hPin (pow_nonneg hB _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingProductRootCap432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingProductPinnedCap432
