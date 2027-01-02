import Step05ActualNativePriorLeadingProductMass432
import Step05ActualNativeJetRootAbsorption432

/-! Each actual inherited physical curvature leaf has its own
exponential price at the same weight ρ. The product uses the sum
of the literal ordered route lengths only once. Pinning one slot
uses that leaf's true root mass, the others' root bounds; no
r-times maximum-route exponential. -/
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
local instance priorHMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

theorem rawTopNativePriorLeafAbsorbedMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (p:List Step)(i j:Fin 4)(c:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let B:=rawTopNativeJetTensorCap432 1 c*rawTopNativeJetPolyCap432 1 η*Real.exp (2*η)*Real.exp (η*(p.length:ℝ))
    (∀x:X,∑q:S,rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c q≤B)∧
    (∀q:S,∑x:X,rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c q≤B):=by
  classical
  intro ρ B
  let E : S ≃ (Fin 1→S) :=
    { toFun := fun q _=>q
      invFun := fun v=>v 0
      left_inv := fun _=>rfl
      right_inv := fun v=>by
        funext t
        fin_cases t
        rfl }
  have h:=rawTopNativePhysicalCovPolarAbsorbedMass432 (k:=1) (m:=M.val) L hn η hη p i j c
  have hEq(x:X)(q:S):rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c q=
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j 1 c)
        (fun t=>rawTopNativePhysicalJetBasis432 ((E q) t))| *
      ∏t:Fin 1,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x)
        (nativeCenteredParent (m:=M.val) L ((E q) t).1.1)):=by
    unfold rawTopNativePriorLeafPrice432
    rw [rawTopNativePriorLeadingLeafTensorEqPolar432]
    simp [E]
  constructor
  · intro x
    let F:=fun q:Fin 1→S=>
      |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j 1 c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
      ∏t:Fin 1,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x)
        (nativeCenteredParent (m:=M.val) L (q t).1.1))
    have he:(∑q:S,rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c q)=∑q:Fin 1→S,F q:=
      Fintype.sum_equiv E (rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c) F (hEq x)
    rw [he]
    exact h.1 x
  · intro q0
    have hPin:=h.2 0 q0
    have he(x:X):rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c q0=
        ∑q:Fin 1→S,if q 0=q0 then
          |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j 1 c)
            (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
          ∏t:Fin 1,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x)
            (nativeCenteredParent (m:=M.val) L (q t).1.1)) else 0:=by
      let F:=fun q:Fin 1→S=>if q 0=q0 then
          |rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j 1 c)
            (fun t=>rawTopNativePhysicalJetBasis432 (q t))| *
          ∏t:Fin 1,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x)
            (nativeCenteredParent (m:=M.val) L (q t).1.1)) else 0
      have he' : (∑q:S,F (E q))=∑q:Fin 1→S,F q:=Fintype.sum_equiv E _ _ (fun _=>rfl)
      change _=∑q,F q
      rw [←he']
      have hF(q:S):F (E q)=if q=q0 then rawTopNativePriorLeafPrice432 (M:=M) L ρ x p i j c q else 0:=by
        unfold F
        change (if q=q0 then _ else 0)=_
        rw [←hEq x q]
      simp_rw [hF]
      simp
    simp_rw [he]
    exact hPin

theorem rawTopNativePriorPinnedHeterogeneousProduct432{r:ℕ}{T:Type}[Fintype T][DecidableEq T]
    (s:Fin r)(q0:T)(F:Fin r→T→ℝ):
    (∑q:Fin r→T,if q s=q0 then ∏t:Fin r,F t (q t) else 0)=
      F s q0 * ∏t∈(Finset.univ:Finset (Fin r)).erase s,∑q:T,F t q:=by
  classical
  let W:=fun (t:Fin r)(q:T)=>if t=s then (if q=q0 then F t q else 0) else F t q
  have h(q:Fin r→T):(if q s=q0 then ∏t:Fin r,F t (q t) else 0)=∏t:Fin r,W t (q t):=by
    by_cases hq:q s=q0
    · rw [if_pos hq]
      apply Finset.prod_congr rfl
      intro t _
      by_cases ht:t=s
      · subst t;simp [W,hq]
      · simp [W,ht]
    · rw [if_neg hq]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [W,hq])
  simp_rw [h,←Fintype.prod_sum]
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  congr 1
  · simp [W]
  · apply Finset.prod_congr rfl
    intro t ht
    simp [W,(Finset.mem_erase.mp ht).1]

theorem rawTopNativePriorLeadingAbsorbedProductMass432{r:ℕ}(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let B:=fun t:Fin r=>rawTopNativeJetTensorCap432 1 (c t)*rawTopNativeJetPolyCap432 1 η*Real.exp (2*η)*Real.exp (η*((p t).length:ℝ))
    (∀x:X,∑q:Fin r→S,∏t:Fin r,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) (q t)≤∏t:Fin r,B t)∧
    (∀s:Fin r,∀q0:S,(∑x:X,∑q:Fin r→S,if q s=q0 then
      ∏t:Fin r,rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p t) (i t) (j t) (c t) (q t) else 0)≤∏t:Fin r,B t):=by
  classical
  intro ρ B
  have h(t:Fin r):=(rawTopNativePriorLeafAbsorbedMass432 (N:=N) (M:=M) L hn η hη (p t) (i t) (j t) (c t))
  constructor
  · intro x
    exact rawTopNativePriorLeadingProductRootCap432 L ρ x p i j c B (fun t=>(h t).1 x)
  · intro s q0
    simp_rw [rawTopNativePriorPinnedHeterogeneousProduct432]
    let V:=fun x:X=>rawTopNativePriorLeafPrice432 (M:=M) L ρ x (p s) (i s) (j s) (c s) q0
    calc
      _≤∑x:X,V x*∏t∈(Finset.univ:Finset (Fin r)).erase s,B t:=by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (by unfold rawTopNativePriorLeafPrice432;positivity)
        exact Finset.prod_le_prod (fun t _=>Finset.sum_nonneg fun q _=>by unfold rawTopNativePriorLeafPrice432;positivity)
          (fun t _=>(h t).1 x)
      _≤B s*∏t∈(Finset.univ:Finset (Fin r)).erase s,B t:=by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((h s).2 q0) (Finset.prod_nonneg fun t _=>by unfold B rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity)
      _=_:=Finset.mul_prod_erase _ _ (Finset.mem_univ s)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeafAbsorbedMass432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorPinnedHeterogeneousProduct432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingAbsorbedProductMass432
