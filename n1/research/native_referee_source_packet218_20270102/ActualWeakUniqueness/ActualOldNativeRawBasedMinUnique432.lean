import ActualOldNativeRawSharedSiteGeometry432
import ActualOldCompactGivenMinSameRaw432
import ActualOldFrameWeakStationaryUnique432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
theorem actualOldRawFramePathGroupAtZero432(U:Config n)(x:Site n)(p:List Step):
    actualFramePathGroup432 U 0 x p=signedTransport U x p:=by
  have h0:actualFrameExpGroup 0=(1:SU2):=by
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (actualFrameExpGroup 0)=(1:Mat2)
    rw [actualFrameExpGroupMatrix,actualFrameExpAtZero432]
  have h0':actualFrameExpGroup (fun _=>0)=1:=h0
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s <;> simp [actualFramePathGroup432,actualFrameStepGroup432,signedTransport,stepUnit,h0,h0',ih]

theorem actualOldNativeBasedRootedMinUnique432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (r0:I)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z-frameH0‖≤(1/2:ℝ))
    (h k:I→SU2)(hr:h r0=1)(kr:k r0=1)
    (hh:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q)
    (hk:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) k≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q):h=k:=by
  obtain ⟨c,z,hz,hzB,_,_,hzY⟩:=actualOldCompactWeakStationaryFromGivenMin432 U r lift σ ε hε hW hsmall r0 h hh
  obtain ⟨d,w,hw,hwB,_,_,hwY⟩:=actualOldCompactWeakStationaryFromGivenMin432 U r lift σ ε hε hW hsmall r0 k hk
  have hzEq:z=w:=actualOldFrameWeakStationaryUnique432 U (actualOrderedFrameTable r lift σ) 0
    s hs hH z w (hbox z hzB) (hbox w hwB) (hzY.trans hwY.symm)
  have hcd:c=d:=by
    have h1:=hz r0
    have h2:=hw r0
    rw [hr,inv_one,one_mul,mul_one,hzEq] at h1
    rw [kr,inv_one,one_mul,mul_one] at h2
    exact h1.symm.trans h2
  funext i
  have h1:=hz i
  have h2:=hw i
  rw [hr,inv_one,one_mul,hzEq,hcd] at h1
  rw [kr,inv_one,one_mul] at h2
  exact mul_left_cancel (h1.symm.trans h2)

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
theorem actualOldNativeSharedRawRootRead432(y:Site M.val):
    (G).site y ((G).root y)=fineCenter step.L step.hL hNM y:=by
  simp [actualOldNativeRawSharedSiteGeometry432,T.rootLift,canonicalRoute,axisRoute,endSigned]

theorem actualOldNativeRawBasedPairRead432(U:Config N.val)(y:Site M.val)(i j:I)(o σ:FrameOrder):
    actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o=
      rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹:=by
  unfold actualOldOrderedCompactBasedPair432
  simp only [actualOldRawFramePathGroupAtZero432,actualOrderedFrameTable]
  rw [actualGaugeReverseTransport]
  unfold rawRoot432 rawPair432
  rw [actualOldNativeSharedRawRootRead432]
  rfl
theorem actualOldNativeRawBasedCost432(U:Config N.val)(y:Site M.val)(σ:FrameOrder)(h:I→SU2):
    totalCost (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ))
      (fun _=>1/24) (fun i=>h i*(rawRoot432 G U y i σ)⁻¹)=
    totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h:=by
  unfold totalCost pairCost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro o _
  rw [actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ]
  have he:(h i*(rawRoot432 G U y i σ)⁻¹)*
      (rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹)*
      (h j*(rawRoot432 G U y j σ)⁻¹)⁻¹=h i*rawPair432 G U y i j o*(h j)⁻¹:=by group
  rw [he]
  norm_num [actualOldUniformReference432,Fintype.card_perm]
theorem actualOldNativeSharedRawRootTransportOne432(U:Config N.val)(y:Site M.val)(σ:FrameOrder):
    rawRoot432 G U y ((G).root y) σ=1:=by
  simp [rawRoot432,actualOldNativeRawSharedSiteGeometry432,T.rootLift,actualOrderedRouteSelf,signedTransport]
theorem actualOldNativeSharedRawRootedMinUnique432(U:Config N.val)(y:Site M.val)(σ:FrameOrder)
    (ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) 0 z-frameH0‖≤(1/2:ℝ))
    (h k:I→SU2)(hr:h T.r0=1)(kr:k T.r0=1)
    (hh:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q)
    (hk:∀q:I→SU2,totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) q):h=k:=by
  let P:=fun i:I=>rawRoot432 G U y i σ
  let hB:=fun i:I=>h i*(P i)⁻¹
  let kB:=fun i:I=>k i*(P i)⁻¹
  have hRoot:P T.r0=1:=actualOldNativeSharedRawRootTransportOne432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y σ
  have hrB:hB T.r0=1:=by simp [hB,hr,hRoot]
  have krB:kB T.r0=1:=by simp [kB,kr,hRoot]
  let Wb:=actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ)
  have hCost:∀f:I→SU2,totalCost Wb (fun _=>1/24) (fun i=>f i*(P i)⁻¹)=
      totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) f:=
    actualOldNativeRawBasedCost432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y σ
  have hb:∀f:I→SU2,totalCost Wb (fun _=>1/24) hB≤totalCost Wb (fun _=>1/24) f:=by
    intro f
    let fR:=fun i:I=>f i*P i
    have he:(fun i=>fR i*(P i)⁻¹)=f:=by funext i; simp [fR]
    calc
      totalCost Wb (fun _=>1/24) hB=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) h:=hCost h
      _≤totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) fR:=hh fR
      _=totalCost Wb (fun _=>1/24) f:=by
        exact (hCost fR).symm.trans (congrArg (totalCost Wb (fun _=>1/24)) he)
  have kb:∀f:I→SU2,totalCost Wb (fun _=>1/24) kB≤totalCost Wb (fun _=>1/24) f:=by
    intro f
    let fR:=fun i:I=>f i*P i
    have he:(fun i=>fR i*(P i)⁻¹)=f:=by funext i; simp [fR]
    calc
      totalCost Wb (fun _=>1/24) kB=totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) k:=hCost k
      _≤totalCost (rawPair432 G U y) (actualOldUniformReference432 FrameOrder) fR:=hk fR
      _=totalCost Wb (fun _=>1/24) f:=by
        exact (hCost fR).symm.trans (congrArg (totalCost Wb (fun _=>1/24)) he)
  have he:=actualOldNativeBasedRootedMinUnique432 U (fineCenter step.L step.hL hNM y) T.lift σ T.r0 ε hε
    hW hsmall s hs hbox hH hB kB hrB krB hb kb
  funext i
  exact mul_right_cancel (congrFun he i)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBasedRootedMinUnique432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBasedCost432

#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawRootedMinUnique432
