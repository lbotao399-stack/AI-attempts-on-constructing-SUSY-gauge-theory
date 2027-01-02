import Step05ActualNativeSignedTensorPolynomial432
import Step05ActualNativeSignedTensorMassTransfer432

/-! Literal original channel roster and normalization, retain the
actual signed root and each numbered stored label. The exact finite
signed averaging is charged on the original fixed roster, not on
the total number of sites. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)
local instance signedAvgN:NeZero N.val:=⟨N.ne_zero⟩
local instance signedAvgM:NeZero M.val:=⟨M.ne_zero⟩
local instance signedAvgMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "H"=>RawTopOrdinarySignedChannel432
local notation "R"=>Site N.val
variable {k:ℕ}

def rawTopNativeSignedAverageRootTensor432(T:R→(Fin k→S)→ℝ)(cut center:RawTopOrdinaryCoordinate432 N)
    (r:H×R)(q:Fin k→S):ℝ:=
  (Fintype.card H:ℝ)⁻¹*rawTopNativeSignedTensorPullback432 N T cut center r.1 r.2 q

theorem rawTopNativeSignedAverageTensorPolynomial432(T:R→(Fin k→S)→ℝ)(cut center:RawTopOrdinaryCoordinate432 N)(A:V):
    rawTopNativeTensorPolynomial432 (rawTopNativeSignedAverageRootTensor432 N T cut center) (fun q:S=>A q.1 q.2)=
      (∑h:H,rawTopNativeTensorPolynomial432 T (fun q:S=>rawTopOrdinarySignedPotential432 N cut center h A q.1 q.2))/
        (Fintype.card H:ℝ):=by
  classical
  let v:=fun q:S=>A q.1 q.2
  have h(h:H):rawTopNativeTensorPolynomial432 (rawTopNativeSignedTensorPullback432 N T cut center h) v=
      rawTopNativeTensorPolynomial432 T (fun q:S=>rawTopOrdinarySignedPotential432 N cut center h A q.1 q.2):=
    (rawTopNativeSignedTensorPolynomial432 N T cut center h A).symm
  calc
    _=(Fintype.card H:ℝ)⁻¹*∑h:H,rawTopNativeTensorPolynomial432
      (rawTopNativeSignedTensorPullback432 N T cut center h) v:=by
      unfold rawTopNativeTensorPolynomial432 rawTopNativeSignedAverageRootTensor432
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc,Finset.mul_sum]
      rfl
    _=_:=by
      rw [div_eq_inv_mul]
      apply congrArg (fun z:ℝ=>(Fintype.card H:ℝ)⁻¹*z)
      exact Finset.sum_congr rfl (fun h' _=>h h')

def rawTopNativeSignedAverageAnchor432(L:ℕ)(cut center:RawTopOrdinaryCoordinate432 N)(r:H×R):NativeSite M.val:=
  nativeCenteredParent L (rawTopOrdinarySignedNativeSite432 N cut center r.1 r.2)

theorem rawTopNativeSignedAverageRootPin432(L:ℕ)(hNM:N.val=L*M.val)(ρ:ℝ)(hρ:0≤ρ)
    (cut center:RawTopOrdinaryCoordinate432 N)(T:R→(Fin k→S)→ℝ)(B:ℝ)
    (hRoot:∀x:R,∑q:Fin k→S,|T x q| *rawTopNativeFineSupTensorWeight432 N (4*ρ) x q≤B)
    (hPin:∀s:Fin k,∀q0:S,(∑x:R,∑q:Fin k→S,if q s=q0 then |T x q| *
      rawTopNativeFineSupTensorWeight432 N (4*ρ) x q else 0)≤B):
    let r0:=rawTopNativeSignedAverageAnchor432 N M L cut center
    let i0:=fun q:S=>nativeCenteredParent (m:=M.val) L q.1.1
    let F:=rawTopNativeSignedAverageRootTensor432 N T cut center
    (∀r:H×R,∑q:Fin k→S,rawTopNativeTensorRootWeight432 r0 i0 ρ F r q≤(Real.exp ρ)^k*B)∧
    (∀s:Fin k,∀q0:S,rawTopNativePinnedTensorMass432 r0 i0 ρ F s q0≤(Real.exp ρ)^k*B):=by
  classical
  intro r0 i0 F
  let C:ℝ:=(Fintype.card H:ℝ)⁻¹
  have hC:0≤C:=by unfold C; positivity
  have hH:(0:ℝ)<Fintype.card H:=by exact_mod_cast Fintype.card_pos
  have hC1:C≤1:=by
    unfold C
    apply inv_le_one_of_one_le₀
    exact_mod_cast (Nat.succ_le_iff.mpr Fintype.card_pos)
  let D:ℝ:=(Real.exp ρ)^k*B
  have hB0:0≤B:=by
    let x:R:=Classical.choice inferInstance
    exact (Finset.sum_nonneg (fun q _=>by unfold rawTopNativeFineSupTensorWeight432; positivity)).trans (hRoot x)
  have hD:0≤D:=mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) hB0
  have h(h:H):=rawTopNativeSignedTensorMassTransfer432 N M L hNM ρ hρ cut center h T B hRoot hPin
  have hF(r:H×R)(q:Fin k→S):rawTopNativeTensorRootWeight432 r0 i0 ρ F r q=
      C*(|rawTopNativeSignedTensorPullback432 N T cut center r.1 r.2 q| *
        rawTopNativeSignedRootTensorWeight432 N M L ρ cut center r.1 r.2 q):=by
    unfold rawTopNativeTensorRootWeight432 F rawTopNativeSignedAverageRootTensor432
    rw [abs_mul,abs_of_nonneg hC,mul_assoc]
    rfl
  constructor
  · intro r
    simp_rw [hF,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ((h r.1).1 r.2) hC).trans (mul_le_of_le_one_left hD hC1)
  · intro s q0
    unfold rawTopNativePinnedTensorMass432
    rw [Fintype.sum_prod_type]
    change (∑h:H,∑x:R,∑q:Fin k→S,if q s=q0 then rawTopNativeTensorRootWeight432 r0 i0 ρ F (h,x) q else 0)≤_
    have he(h:H)(x:R)(q:Fin k→S):(if q s=q0 then rawTopNativeTensorRootWeight432 r0 i0 ρ F (h,x) q else 0)=
      C*(if q s=q0 then |rawTopNativeSignedTensorPullback432 N T cut center h x q| *
        rawTopNativeSignedRootTensorWeight432 N M L ρ cut center h x q else 0):=by
      by_cases hq:q s=q0
      · rw [if_pos hq,if_pos hq,hF]
      · rw [if_neg hq,if_neg hq,mul_zero]
    simp_rw [he,←Finset.mul_sum]
    rw [Finset.mul_sum]
    calc
      _≤∑h:H,C*D:=Finset.sum_le_sum (fun h' _=>mul_le_mul_of_nonneg_left ((h h').2 s q0) hC)
      _=D:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        change (Fintype.card H:ℝ)*((Fintype.card H:ℝ)⁻¹*D)=D
        rw [←mul_assoc,mul_inv_cancel₀ hH.ne',one_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedAverageTensorPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedAverageRootPin432
