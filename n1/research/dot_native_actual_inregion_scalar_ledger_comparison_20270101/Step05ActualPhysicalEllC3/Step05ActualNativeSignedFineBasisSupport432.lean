import Step05ActualNativeSignedPhysicalParentPath432
import Step05ActualNativeJointAnchor432
import Step05ActualNativeJointGram432

/-! Actual signed F1 on a literal original joint coordinate basis
vector. Stored positive/negative reads respectively use the true
signed source or predecessor. The only nonzero face columns lie
within two parent steps of the actual signed root. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance sBasisN:NeZero N.val:=⟨N.ne_zero⟩
local instance sBasisM:NeZero M.val:=⟨M.ne_zero⟩
local instance sBasisMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => RawTopOriginalJointTangent432 N M
local instance signedFineBasisDecEq:DecidableEq Y:=Classical.decEq _

theorem rawTopNativeSignedFineBasisReadZero432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (p:Y)(e:Link N.val)(c:Fin 3)
    (hFar:1<dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h e.1))
      (rawTopNativeJointAnchor432 (N:=N) (M:=M) L p)):
    rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) e c=0:=by
  classical
  let x:=rawTopOrdinarySignedNativeSite432 N cut center h e.1
  let j:=h.1 e.2
  let a:=rawTopNativeJointAnchor432 (N:=N) (M:=M) L
  have hpos:(Sum.inl ((x,j),c):Y)≠p:=by
    intro he
    have hh:=congrArg a he
    change nativeCenteredParent (m:=M.val) L x=a p at hh
    change 1<dist (nativeCenteredParent (m:=M.val) L x) (a p) at hFar
    rw [←hh,dist_self] at hFar
    norm_num at hFar
  have hneg:(Sum.inl ((retreat x j,j),c):Y)≠p:=by
    intro he
    have hh:=congrArg a he
    change nativeCenteredParent (m:=M.val) L (retreat x j)=a p at hh
    have hd:=actualOldNativeParentStepDist432 L hNM x (.inr j)
    change dist (nativeCenteredParent (m:=M.val) L x) (nativeCenteredParent (m:=M.val) L (retreat x j))≤1 at hd
    change 1<dist (nativeCenteredParent (m:=M.val) L x) (a p) at hFar
    rw [←hh] at hFar
    linarith
  unfold rawTopOrdinarySignedPotential432 rawTopOriginalJointFine432
  by_cases he:h.2 e.2=true
  · simp [he,Pi.single_apply,x,j,hpos]
  · simp [he,Pi.single_apply,x,j,hneg]

theorem rawTopNativeSignedFineBasisCurlZero432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (p:Y)(x:Site N.val)(i j:Fin 4)(c:Fin 3)
    (hFar:2<dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (rawTopNativeJointAnchor432 (N:=N) (M:=M) L p)):
    curl (fun e=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) e c) x i j=0:=by
  let a:=fun z:Site N.val=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h z)
  let b:=rawTopNativeJointAnchor432 (N:=N) (M:=M) L p
  have h0:1<dist (a x) b:=by change 2<dist (a x) b at hFar;linarith
  have h1(k:Fin 4):1<dist (a (advance x k)) b:=by
    have hDist:=rawTopNativeSignedPhysicalParentAdvanceDist432 N M L hNM cut center h x k
    have ht:=dist_triangle (a x) (a (advance x k)) b
    change dist (a x) (a (advance x k))≤1 at hDist
    change 2<dist (a x) b at hFar
    linarith
  unfold curl
  dsimp only
  rw [rawTopNativeSignedFineBasisReadZero432 N M L hNM cut center h p (x,i) c h0,
    rawTopNativeSignedFineBasisReadZero432 N M L hNM cut center h p (advance x i,j) c (h1 i),
    rawTopNativeSignedFineBasisReadZero432 N M L hNM cut center h p (advance x j,i) c (h1 j),
    rawTopNativeSignedFineBasisReadZero432 N M L hNM cut center h p (x,j) c h0]
  ring

theorem rawTopNativeSignedFineBasisReadAbs432
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (p:Y)(e:Link N.val)(c:Fin 3):
    |rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) e c|≤1:=by
  classical
  unfold rawTopOrdinarySignedPotential432 rawTopOriginalJointFine432
  split <;> simp [Pi.single_apply] <;> split <;> norm_num

theorem rawTopNativeSignedFineBasisCurlAbs432
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (p:Y)(x:Site N.val)(i j:Fin 4)(c:Fin 3):
    |curl (fun e=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) e c) x i j|≤4:=by
  have h1:=rawTopNativeSignedFineBasisReadAbs432 N M cut center h p (x,i) c
  have h2:=rawTopNativeSignedFineBasisReadAbs432 N M cut center h p (advance x i,j) c
  have h3:=rawTopNativeSignedFineBasisReadAbs432 N M cut center h p (advance x j,i) c
  have h4:=rawTopNativeSignedFineBasisReadAbs432 N M cut center h p (x,j) c
  simp only [abs_le] at h1 h2 h3 h4 ⊢
  unfold curl
  constructor <;> linarith

theorem rawTopNativeSignedFineBasisCurlWeighted432(L:ℕ)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (η:ℝ)(hη:0≤η)(p:Y)(x:Site N.val)(i j:Fin 4)(c:Fin 3):
    let D:=dist (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x))
      (rawTopNativeJointAnchor432 (N:=N) (M:=M) L p)
    Real.exp (η*D)*|curl (fun e=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) e c) x i j|≤
      4*Real.exp (2*η):=by
  intro D
  by_cases hd:D≤2
  · calc
      _≤Real.exp (2*η)*4:=mul_le_mul
        (Real.exp_le_exp.mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hd hη))
        (rawTopNativeSignedFineBasisCurlAbs432 N M cut center h p x i j c) (abs_nonneg _) (Real.exp_nonneg _)
      _=_:=mul_comm _ _
  · rw [rawTopNativeSignedFineBasisCurlZero432 N M L hNM cut center h p x i j c (lt_of_not_ge hd),abs_zero,mul_zero]
    positivity

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineBasisCurlZero432

#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineBasisCurlAbs432

#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedFineBasisCurlWeighted432
