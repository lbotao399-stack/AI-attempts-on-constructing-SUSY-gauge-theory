import ActualOldNativeRawUniformStationary432
import ActualOldFrameWeakStationaryUnique432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
theorem actualOldNativeBasedRootedUniformUnique432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (r0:I)(ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)
    (hBsmall:actualOldNativeUniformLogBound432 ε<Real.pi)
    (rev:FrameOrder≃FrameOrder)
    (hRev:∀i j o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) j i (rev o)=
      (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)⁻¹)
    (hSelf:∀i o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i i o=1)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian U (actualOrderedFrameTable r lift σ) 0 z-frameH0‖≤(1/2:ℝ))
    (h k:I→SU2)(hr:h r0=1)(kr:k r0=1)
    (hh:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q)
    (hk:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) k≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q):h=k:=by
  obtain ⟨c,z,hz,hzB,hzY⟩:=actualOldNativeUniformStationaryFromRooted432 U r lift σ ε hε hsmall hBsmall
    r0 rev hRev hSelf hW h hr hh
  obtain ⟨d,w,hw,hwB,hwY⟩:=actualOldNativeUniformStationaryFromRooted432 U r lift σ ε hε hsmall hBsmall
    r0 rev hRev hSelf hW k kr hk
  have hzEq:z=w:=actualOldFrameWeakStationaryUnique432 U (actualOrderedFrameTable r lift σ) 0
    s hs hH z w (hbox z hzB) (hbox w hwB) (hzY.trans hwY.symm)
  have hcd:c=d:=by
    have h1:=hz r0
    have h2:=hw r0
    rw [hr,mul_one,hzEq] at h1
    rw [kr,mul_one] at h2
    exact h1.symm.trans h2
  funext i
  have h1:=hz i
  have h2:=hw i
  rw [hzEq,hcd] at h1
  exact mul_left_cancel (h1.symm.trans h2)

theorem actualOldNativeUniformThresholdChoose432:
    ∃ρ ε0:ℝ,0<ρ∧0<ε0∧
      (∀ε:ℝ,0≤ε→ε≤ε0→3*ε<1∧ε<ρ∧actualOldNativeUniformLogBound432 ε<ρ∧
        actualOldNativeUniformLogBound432 ε<Real.pi)∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2):=by
  obtain ⟨ρ,hρ,hcap⟩:=actualOldNativeBasedUniformThreshold432
  let c:=actualOldNativeUniformLogBound432 1
  have hc:0≤c:=actualOldNativeUniformLogBoundNonneg432 1 (by norm_num)
  let μ:=min (min ρ Real.pi) (1/3)
  have hμ:0<μ:=lt_min (lt_min hρ Real.pi_pos) (by norm_num)
  let ε0:=μ/(2*(1+c))
  have he0:0<ε0:=by unfold ε0; positivity
  refine ⟨ρ,ε0,hρ,he0,?_,hcap⟩
  intro ε hε he
  have hh:(2*(1+c))*ε0=μ:=by unfold ε0; field_simp
  have hm:=mul_le_mul_of_nonneg_left he (show 0≤2*(1+c) by positivity)
  rw [hh] at hm
  have h1:ε<μ:=by nlinarith [mul_nonneg hc hε]
  have hB:actualOldNativeUniformLogBound432 ε<μ:=by
    rw [show actualOldNativeUniformLogBound432 ε=c*ε by unfold c actualOldNativeUniformLogBound432;ring]
    nlinarith [mul_nonneg hc hε]
  have hμρ:μ≤ρ:=(min_le_left _ _).trans (min_le_left _ _)
  have hμπ:μ≤Real.pi:=(min_le_left _ _).trans (min_le_right _ _)
  have hμ1:μ≤1/3:=min_le_right _ _
  exact ⟨by linarith [h1.trans_le hμ1],h1.trans_le hμρ,hB.trans_le hμρ,hB.trans_le hμπ⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBasedRootedUniformUnique432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformThresholdChoose432
