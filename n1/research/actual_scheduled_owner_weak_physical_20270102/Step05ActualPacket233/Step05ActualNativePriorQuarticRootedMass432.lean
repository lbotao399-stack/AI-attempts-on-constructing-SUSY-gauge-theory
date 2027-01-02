import Step05ActualNativePriorQuarticLeafMass432
import Step05ActualNativeDependentProductPinned432

/-! Rooted and pinned price for one actual inherited C3 quartic
term. Reindex by the exact dependent slot equivalence; its weight
is the same four true external numbered legs, not their distinct
labels. Then sum the three true placements of coefficient two. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance quarticRootMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "SS"=>RawTopNativePhysicalJetSlot432 N.val
local notation "X"=>Site N.val

def rawTopNativePriorQuarticIndexEquiv432(j:Fin 3):Fin 4≃(Σ i:Fin 3,Fin (rawTopNativePriorQuarticLeafDegree432 j i)) where
  toFun s:=if h:s.val<3 then ⟨⟨s.val,h⟩,rawTopNativePriorQuarticFirst432 j ⟨s.val,h⟩⟩
    else ⟨j,rawTopNativePriorQuarticSecond432 j⟩
  invFun v:=if v.2.val=0 then Fin.castAdd 1 v.1 else 3
  left_inv s:=by
    fin_cases s <;> rfl
  right_inv v:=by
    rcases v with ⟨i,t⟩
    by_cases h:t.val=0
    · have ht:t=rawTopNativePriorQuarticFirst432 j i:=Fin.ext h
      subst t
      simp [rawTopNativePriorQuarticFirst432]
    · have hi:i=j:=by
        by_contra hh
        have ht:t.val<(if i=j then 2 else 1):=t.isLt
        simp only [if_neg hh] at ht
        omega
      subst i
      have ht:t.val=1:=by
        have hlt:t.val<2:=by simpa only [rawTopNativePriorQuarticLeafDegree432,if_pos rfl,if_true] using t.isLt
        omega
      have he:t=rawTopNativePriorQuarticSecond432 j:=Fin.ext ht
      subst t
      simp [rawTopNativePriorQuarticSecond432]

theorem rawTopNativePriorQuarticSlotWeight432(j:Fin 3)(w:SS→ℝ)(q:Fin 4→SS):
    (∏t:Fin 4,w (q t))=
      ∏i:Fin 3,∏t:Fin (rawTopNativePriorQuarticLeafDegree432 j i),
        w (rawTopNativePriorQuarticLeafLabel432 N j i q t):=by
  let E:=rawTopNativePriorQuarticIndexEquiv432 j
  have h:=Fintype.prod_equiv E (fun t:Fin 4=>w (q t))
    (fun p:(Σ i:Fin 3,Fin (rawTopNativePriorQuarticLeafDegree432 j i))=>
      w (rawTopNativePriorQuarticLeafLabel432 N j p.1 q p.2)) (fun t=>by
        have hh:=E.left_inv t
        change (if (E t).2.val=0 then Fin.castAdd 1 (E t).1 else 3)=t at hh
        unfold rawTopNativePriorQuarticLeafLabel432
        by_cases ht:(E t).2.val=0
        · rw [if_pos ht] at hh ⊢
          rw [hh]
        · rw [if_neg ht] at hh ⊢
          rw [hh])
  rw [h,Fintype.prod_sigma]

theorem rawTopNativePriorQuarticSlotPinned432(j:Fin 3)(s:Fin 4):
    ∃i:Fin 3,∃t:Fin (rawTopNativePriorQuarticLeafDegree432 j i),
      ∀q:Fin 4→SS,rawTopNativePriorQuarticLeafLabel432 N j i q t=q s:=by
  fin_cases s
  · exact ⟨0,rawTopNativePriorQuarticFirst432 j 0,fun q=>rfl⟩
  · exact ⟨1,rawTopNativePriorQuarticFirst432 j 1,fun q=>rfl⟩
  · exact ⟨2,rawTopNativePriorQuarticFirst432 j 2,fun q=>rfl⟩
  · exact ⟨j,rawTopNativePriorQuarticSecond432 j,fun q=>rfl⟩

theorem rawTopNativePriorQuarticRootTermMass432(L:ℕ)(hn:N.val=L*M.val)(η:ℝ)(hη:0<η)
    (z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(j:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 2
    let k:=rawTopNativePriorQuarticLeafDegree432 j
    let B:=fun i:Fin 3=>rawTopNativeJetTensorCap432 (k i) (c i)*rawTopNativeJetPolyCap432 (k i) η*Real.exp (2*η)*
      Real.exp (η*((rawTopDirectC3Route432 z i).length:ℝ))
    let w:=rawTopNativePriorQuarticLeafWeight432 (M:=M) 4 L ρ
    (∀x:X,∑q:Fin 4→SS,|rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q| *w x q≤∏i:Fin 3,B i)∧
    (∀s:Fin 4,∀q0:SS,(∑x:X,∑q:Fin 4→SS,if q s=q0 then
      |rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q| *w x q else 0)≤∏i:Fin 3,B i):=by
  classical
  intro ρ k B w
  let E:=rawTopNativePriorQuarticSlotEquiv432 N j
  let F:=fun (x:X)(i:Fin 3)(q:Fin (k i)→SS)=>rawTopNativePriorQuarticLeafPrice432 (M:=M) L ρ x z f c j i q
  have hLeaf(i:Fin 3):=(rawTopNativePriorQuarticLeafAbsorbedMass432 (N:=N) (M:=M) L hn η hη z f c j i)
  have hB(i:Fin 3):0≤B i:=by unfold B rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
  have hF(x:X)(i:Fin 3)(q:Fin (k i)→SS):0≤F x i q:=by unfold F rawTopNativePriorQuarticLeafPrice432 rawTopNativePriorQuarticLeafWeight432;positivity
  have he(x:X)(q:Fin 4→SS):|rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q| *w x q=
      ∏i:Fin 3,F x i (E q i):=by
    unfold rawTopNativeC3PriorQuarticRootTensorTerm432 w rawTopNativePriorQuarticLeafWeight432 F rawTopNativePriorQuarticLeafPrice432
    rw [Finset.abs_prod,Finset.prod_mul_distrib]
    have hW:=rawTopNativePriorQuarticSlotWeight432 (N:=N) j
      (fun e:SS=>Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L e.1.1))) q
    congr 1
  constructor
  · intro x
    rw [Fintype.sum_equiv E (fun q=>|rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q| *w x q) (fun v:(∀i:Fin 3,Fin (k i)→SS)=>∏i:Fin 3,F x i (v i)) (he x),←Fintype.prod_sum]
    exact Finset.prod_le_prod (fun i _=>Finset.sum_nonneg fun q _=>hF x i q) (fun i _=>(hLeaf i).1 x)
  · intro s q0
    obtain ⟨i,t,hSlot⟩:=rawTopNativePriorQuarticSlotPinned432 (N:=N) j s
    have hEq(x:X):
        (∑q:Fin 4→SS,if q s=q0 then |rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q| *w x q else 0)=
        (∑v:(∀i:Fin 3,Fin (k i)→SS),if v i t=q0 then ∏u:Fin 3,F x u (v u) else 0):=by
      apply Fintype.sum_equiv E
      intro q
      rw [he]
      change (if q s=q0 then _ else 0)=(if rawTopNativePriorQuarticLeafLabel432 N j i q t=q0 then _ else 0)
      rw [hSlot q]
    have hAll(x:X): (∑q:Fin 4→SS,if q s=q0 then |rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j q| *w x q else 0)=
        (∑q:Fin (k i)→SS,if q t=q0 then F x i q else 0)*
          (∏u∈(Finset.univ:Finset (Fin 3)).erase i,∑q:Fin (k u)→SS,F x u q):=
      (hEq x).trans (rawTopNativeDependentPinnedProductSum432 (S:=fun u:Fin 3=>Fin (k u)→SS) i (fun q=>q t=q0) (F x))
    calc
      _=∑x:X,(∑q:Fin (k i)→SS,if q t=q0 then F x i q else 0)*
          (∏u∈(Finset.univ:Finset (Fin 3)).erase i,∑q:Fin (k u)→SS,F x u q):=Finset.sum_congr rfl (fun x _=>hAll x)
      _≤∑x:X,(∑q:Fin (k i)→SS,if q t=q0 then F x i q else 0)*
          (∏u∈(Finset.univ:Finset (Fin 3)).erase i,B u):=by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun q _=>by split <;> simp [hF])
        exact Finset.prod_le_prod (fun u _=>Finset.sum_nonneg fun q _=>hF x u q) (fun u _=>(hLeaf u).1 x)
      _≤B i*∏u∈(Finset.univ:Finset (Fin 3)).erase i,B u:=by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((hLeaf i).2 t q0) (Finset.prod_nonneg fun _ _=>hB _)
      _=_:=Finset.mul_prod_erase _ _ (Finset.mem_univ i)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticSlotWeight432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticSlotPinned432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticRootTermMass432
