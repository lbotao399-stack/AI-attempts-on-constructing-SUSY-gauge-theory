import Step05ActualNativePriorLeadingHeteroMass432
import Step05ActualNativePriorBankDerivativeRadial432

/-! Actual inherited C3/C4 leading physical monomial price at each
original cover label. Same numbered physical root and relative route
length, same colors, no maximum over all path lengths. The available
bank width pays precisely the product's summed route length. -/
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
local instance priorCoverMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativePriorLeadingUniformLeafCap432(η:ℝ):ℝ:=
  1+∑c:Fin 3,rawTopNativeJetTensorCap432 1 c*rawTopNativeJetPolyCap432 1 η*Real.exp (2*η)

theorem rawTopNativePriorLeadingUniformLeafCapNonneg432(η:ℝ)(hη:0<η):
    0≤rawTopNativePriorLeadingUniformLeafCap432 η:=by
  unfold rawTopNativePriorLeadingUniformLeafCap432 rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432
  positivity

theorem rawTopNativePriorLeadingUniformLeafCapBound432(η:ℝ)(hη:0<η)(c:Fin 3):
    rawTopNativeJetTensorCap432 1 c*rawTopNativeJetPolyCap432 1 η*Real.exp (2*η)≤
      rawTopNativePriorLeadingUniformLeafCap432 η:=by
  unfold rawTopNativePriorLeadingUniformLeafCap432
  have h:=Finset.single_le_sum (f:=fun c:Fin 3=>rawTopNativeJetTensorCap432 1 c*
      rawTopNativeJetPolyCap432 1 η*Real.exp (2*η))
    (fun i _=>by unfold rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity)
    (Finset.mem_univ c)
  linarith

theorem rawTopNativePriorLeadingProductCapPrice432{r:ℕ}(η:ℝ)(hη:0<η)(p:Fin r→List Step)(c:Fin r→Fin 3):
    (∏t:Fin r,rawTopNativeJetTensorCap432 1 (c t)*rawTopNativeJetPolyCap432 1 η*
      Real.exp (2*η)*Real.exp (η*((p t).length:ℝ)))≤
      (rawTopNativePriorLeadingUniformLeafCap432 η)^r*
        Real.exp (η*(∑t:Fin r,((p t).length:ℝ))):=by
  calc
    _≤∏t:Fin r,rawTopNativePriorLeadingUniformLeafCap432 η*Real.exp (η*((p t).length:ℝ)):=by
      apply Finset.prod_le_prod
      · intro t _;unfold rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
      · intro t _
        exact mul_le_mul_of_nonneg_right (rawTopNativePriorLeadingUniformLeafCapBound432 η hη (c t)) (Real.exp_nonneg _)
    _=_:=by rw [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum];simp

theorem rawTopNativeC3PriorLeadingCoverMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let B:=(rawTopNativePriorLeadingUniformLeafCap432 η)^3*Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ))
    (∀x:X,∑q:Fin 3→S,
      |rawTopNativeC3PriorLeadingRootTensor432 N x z f c q| *
      ∏t:Fin 3,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1))≤B)∧
    (∀s:Fin 3,∀q0:S,(∑x:X,∑q:Fin 3→S,if q s=q0 then
      |rawTopNativeC3PriorLeadingRootTensor432 N x z f c q| *
      ∏t:Fin 3,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1)) else 0)≤B):=by
  intro ρ B
  let p:=rawTopDirectC3Route432 z
  let i:=fun t:Fin 3=>orderedFaceAxis (f t) 0
  let j:=fun t:Fin 3=>orderedFaceAxis (f t) 1
  have h:=rawTopNativePriorLeadingAbsorbedProductMass432 (N:=N) (M:=M) L hn η hη p i j c
  have hPrice:=rawTopNativePriorLeadingProductCapPrice432 η hη p c
  have hLen:(∑t:Fin 3,((p t).length:ℝ))=(rawTopActualC3RouteLength432 z:ℝ):=by
    simp [p,rawTopActualC3RouteLength432,Fin.sum_univ_three]
  rw [hLen] at hPrice
  have he(x:X)(q:Fin 3→S):
      |rawTopNativeC3PriorLeadingRootTensor432 N x z f c q| *
      ∏t:Fin 3,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1))=
      ∏t:Fin 3,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) (q t):=by
    unfold rawTopNativeC3PriorLeadingRootTensor432 rawTopNativePriorLeafPrice432
    rw [Finset.abs_prod,Finset.prod_mul_distrib]
  simp_rw [he]
  exact ⟨fun x=>(h.1 x).trans hPrice,fun s q0=>(h.2 s q0).trans hPrice⟩

theorem rawTopNativeC4PriorLeadingCoverMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let B:=(rawTopNativePriorLeadingUniformLeafCap432 η)^4*Real.exp (η*(rawTopActualC4RouteLength432 z:ℝ))
    (∀x:X,∑q:Fin 4→S,
      |rawTopNativeC4PriorLeadingRootTensor432 N x z f c q| *
      ∏t:Fin 4,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1))≤B)∧
    (∀s:Fin 4,∀q0:S,(∑x:X,∑q:Fin 4→S,if q s=q0 then
      |rawTopNativeC4PriorLeadingRootTensor432 N x z f c q| *
      ∏t:Fin 4,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1)) else 0)≤B):=by
  intro ρ B
  let p:=rawTopDirectC4Route432 z
  let i:=fun t:Fin 4=>orderedFaceAxis (f t) 0
  let j:=fun t:Fin 4=>orderedFaceAxis (f t) 1
  have h:=rawTopNativePriorLeadingAbsorbedProductMass432 (N:=N) (M:=M) L hn η hη p i j c
  have hPrice:=rawTopNativePriorLeadingProductCapPrice432 η hη p c
  have hLen:(∑t:Fin 4,((p t).length:ℝ))=(rawTopActualC4RouteLength432 z:ℝ):=by
    simp [p,rawTopActualC4RouteLength432,Fin.sum_univ_succ]
    ring
  rw [hLen] at hPrice
  have he(x:X)(q:Fin 4→S):
      |rawTopNativeC4PriorLeadingRootTensor432 N x z f c q| *
      ∏t:Fin 4,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (q t).1.1))=
      ∏t:Fin 4,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) (q t):=by
    unfold rawTopNativeC4PriorLeadingRootTensor432 rawTopNativePriorLeafPrice432
    rw [Finset.abs_prod,Finset.prod_mul_distrib]
  simp_rw [he]
  exact ⟨fun x=>(h.1 x).trans hPrice,fun s q0=>(h.2 s q0).trans hPrice⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorLeadingCoverMass432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC4PriorLeadingCoverMass432
