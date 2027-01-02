import Step05ActualNativeSignedFineRootDist432
import Step05ActualNativeSignedTensorPolynomial432
import Step05ActualNativePriorLeadingCoverSum432

/-! Exact signed reindex price of any actual original fine rooted tensor.
The original unsigned bank is evaluated at true fine metric, L=1.
The actual signed output is anchored at the true signed fine root's
physical coarse parent. A fourfold decay reserve and one predecessor
per numbered slot pay both root and pinned masses. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N M:ℕ+)
local instance signedMassN:NeZero N.val:=⟨N.ne_zero⟩
local instance signedMassM:NeZero M.val:=⟨M.ne_zero⟩
local instance signedMassMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "R"=>Site N.val
variable {k:ℕ}

def rawTopNativeFineSupTensorWeight432(ρ:ℝ)(x:R)(q:Fin k→S):ℝ:=
  ∏t:Fin k,Real.exp (ρ*(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (toNativeSite x) (toNativeSite (q t).1.1):ℝ))

def rawTopNativeSignedRootTensorWeight432(L:ℕ)(ρ:ℝ)(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:R)(q:Fin k→S):ℝ:=
  ∏t:Fin k,Real.exp (ρ*dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
    (nativeCenteredParent (m:=M.val) L (q t).1.1))

theorem rawTopNativeFineSupTensorWeightEq432(ρ:ℝ)(x:R)(q:Fin k→S):
    rawTopNativeFineSupTensorWeight432 N ρ x q=
      rawTopNativePriorTensorWeight432 (N:=N) (M:=N) 1 ρ x q:=by
  unfold rawTopNativeFineSupTensorWeight432 rawTopNativePriorTensorWeight432
  apply Finset.prod_congr rfl
  intro t _
  change Real.exp (ρ*(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (toNativeSite x) (toNativeSite (q t).1.1):ℝ))=
    Real.exp (ρ*(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (nativeCenteredParent (m:=N.val) 1 x) (nativeCenteredParent (m:=N.val) 1 (q t).1.1):ℝ))
  have he(y:Site N.val):nativeCenteredParent (m:=N.val) 1 y=toNativeSite y:=by
    funext j
    simp [nativeCenteredParent,toNativeSite]
  rw [he,he]

theorem rawTopNativeSignedRootTensorWeightPrice432(L:ℕ)(hNM:N.val=L*M.val)(ρ:ℝ)(hρ:0≤ρ)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)(x:R)(q:Fin k→S):
    rawTopNativeSignedRootTensorWeight432 N M L ρ cut center h x
      (fun t=>rawTopNativeSignedStoredSlotEquiv432 N cut center h (q t))≤
      (Real.exp ρ)^k*rawTopNativeFineSupTensorWeight432 N (4*ρ) x q:=by
  unfold rawTopNativeSignedRootTensorWeight432 rawTopNativeFineSupTensorWeight432
  calc
    _≤∏t:Fin k,Real.exp ρ*Real.exp ((4*ρ)*(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
      (toNativeSite x) (toNativeSite (q t).1.1):ℝ)):=by
      apply Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _)
      intro t _
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hd:=rawTopNativeSignedFineRootDist432 N M L hNM cut center h x (q t)
      change ρ*dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
        (nativeCenteredParent (m:=M.val) L (rawTopNativeSignedStoredSlot432 N cut center h (q t)).1.1)≤_
      exact (mul_le_mul_of_nonneg_left hd hρ).trans_eq (by ring)
    _=_:=by rw [Finset.prod_mul_distrib];simp

theorem rawTopNativeSignedTensorPullbackAbs432(T:R→(Fin k→S)→ℝ)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)(x:R)(q:Fin k→S):
    |rawTopNativeSignedTensorPullback432 N T cut center h x
      (fun t=>rawTopNativeSignedStoredSlotEquiv432 N cut center h (q t))|=|T x q|:=by
  unfold rawTopNativeSignedTensorPullback432
  simp only [Equiv.symm_apply_apply,abs_mul,Finset.abs_prod]
  have hS(t:Fin k):|(if h.2 (q t).1.2 then 1 else -1:ℝ)|=1:=by split <;> norm_num
  simp_rw [hS]
  simp

theorem rawTopNativeSignedTensorMassTransfer432(L:ℕ)(hNM:N.val=L*M.val)(ρ:ℝ)(hρ:0≤ρ)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (T:R→(Fin k→S)→ℝ)(B:ℝ)
    (hRoot:∀x:R,∑q:Fin k→S,|T x q| *rawTopNativeFineSupTensorWeight432 N (4*ρ) x q≤B)
    (hPin:∀s:Fin k,∀q0:S,(∑x:R,∑q:Fin k→S,if q s=q0 then |T x q| *
      rawTopNativeFineSupTensorWeight432 N (4*ρ) x q else 0)≤B):
    (∀x:R,∑q:Fin k→S,|rawTopNativeSignedTensorPullback432 N T cut center h x q| *
      rawTopNativeSignedRootTensorWeight432 N M L ρ cut center h x q≤(Real.exp ρ)^k*B)∧
    (∀s:Fin k,∀q0:S,(∑x:R,∑q:Fin k→S,if q s=q0 then |rawTopNativeSignedTensorPullback432 N T cut center h x q| *
      rawTopNativeSignedRootTensorWeight432 N M L ρ cut center h x q else 0)≤(Real.exp ρ)^k*B):=by
  classical
  let E:=rawTopNativeSignedStoredSlotEquiv432 N cut center h
  let D:(Fin k→S)≃(Fin k→S):=Equiv.piCongrRight (fun _=>E)
  let W:=rawTopNativeSignedRootTensorWeight432 N M (k:=k) L ρ cut center h
  let P:=rawTopNativeSignedTensorPullback432 N T cut center h
  let C:ℝ:=(Real.exp ρ)^k
  have hC:0≤C:=pow_nonneg (Real.exp_nonneg _) _
  have hPoint(x:R)(q:Fin k→S):|P x (D q)| *W x (D q)≤
      C*(|T x q| *rawTopNativeFineSupTensorWeight432 N (4*ρ) x q):=by
    change |rawTopNativeSignedTensorPullback432 N T cut center h x
      (fun t=>rawTopNativeSignedStoredSlotEquiv432 N cut center h (q t))| * _ ≤ _
    rw [rawTopNativeSignedTensorPullbackAbs432 N T cut center h x q]
    exact (mul_le_mul_of_nonneg_left (rawTopNativeSignedRootTensorWeightPrice432 N M L hNM ρ hρ cut center h x q)
      (abs_nonneg _)).trans_eq (by ring)
  constructor
  · intro x
    calc
      _=∑q:Fin k→S,|P x (D q)| *W x (D q):=(Fintype.sum_equiv D _ _ (fun _=>rfl)).symm
      _≤∑q:Fin k→S,C*(|T x q| *rawTopNativeFineSupTensorWeight432 N (4*ρ) x q):=
        Finset.sum_le_sum (fun q _=>hPoint x q)
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hRoot x) hC
  · intro s q0
    calc
      _=∑x:R,∑q:Fin k→S,if D q s=q0 then |P x (D q)| *W x (D q) else 0:=by
        apply Finset.sum_congr rfl;intro x _
        exact (Fintype.sum_equiv D _ _ (fun _=>rfl)).symm
      _≤∑x:R,∑q:Fin k→S,C*(if q s=E.symm q0 then |T x q| *rawTopNativeFineSupTensorWeight432 N (4*ρ) x q else 0):=by
        apply Finset.sum_le_sum;intro x _
        apply Finset.sum_le_sum;intro q _
        change (if E (q s)=q0 then _ else 0)≤_
        by_cases hh:q s=E.symm q0
        · have he:E (q s)=q0:=by rw [hh,E.apply_symm_apply]
          rw [if_pos hh,if_pos he]
          exact hPoint x q
        · have he:E (q s)≠q0:=fun hp=>hh (by exact (E.injective (hp.trans (E.apply_symm_apply q0).symm)))
          rw [if_neg hh,if_neg he,mul_zero]
      _≤_:=by simp_rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hPin s (E.symm q0)) hC
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineSupTensorWeightEq432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedRootTensorWeightPrice432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedTensorMassTransfer432
