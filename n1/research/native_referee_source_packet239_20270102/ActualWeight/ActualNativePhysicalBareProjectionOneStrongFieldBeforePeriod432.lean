import ActualNativePhysicalBareProjectionStrongFieldBeforePeriod432
import ActualNativeLocalPrimitivePhysicalFieldsOnly432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {m0:ℕ}[NeZero m0]{I J Read:Type}
variable {A:ActualCountableColorPath I J Read}
    {f:I→NativeSite m0}{g:J→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
theorem actualNativePhysicalStrongBudgetSameReach432(u v:ActualNativePhysicalPathReach432 A f g s a)
    (ha:0<a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b:ActualNativeJetTriple432)
    (hv:ActualNativePhysicalStrongJetBudget432 v P ν b):
    ActualNativePhysicalStrongJetBudget432 u P ν b:=by
  have hlen:(fun i j p=>(u.len i j p:ℝ))=(fun i j p=>(v.len i j p:ℝ)):=by
    funext i j p
    exact_mod_cast actualNativePhysicalReachLengthEq432 u v (ActualOldNativeFixedCountableShape432.refl A) ha i j p
  unfold ActualNativePhysicalStrongJetBudget432 actualNativePhysicalStrongWeight432 at hv ⊢
  rw [hlen]
  exact hv

variable {n m:ℕ}[NeZero n][NeZero m]{T:Type}
local notation "X" => (Link n×Fin 3→ℝ)
variable (cut:NativeSite n)(rm:Link n→List T)(a ν:ℝ)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (r:T→NativeSite m)(hr:∀e x,x∈rm e → r x=nativeCenteredParent (m:=m) L e.1)
/-- The old and new actual grouped Reach are attached to the same
same-field original bank. Reentry from actual Uexp0 to pure one uses
only actual field equality, preserving the exact common envelope. -/
theorem actualNativeBareProjectionReferenceSameField432(U V:Config n)(hUV:U=V)(ha:0<a)
    (R:ℝ)(b:ActualNativeJetTriple432)
    (pf:ActualNativePathField432 (actualOldNativeBareInitialCutColorProjectionBank432 cut U rm 1 a) X)
    (P:ActualNativeCommonPathJetEnvelope432 (actualOldNativeBareInitialCutColorProjectionBank432 cut U rm 1 a))
    (hAt:∀v:X,actualNativePathFieldAt432 _ pf v=
      actualOldNativeBareInitialCutColorProjectionBank432 cut (fun e=>actualFrameExpGroup (fun c=>v (e,c))) rm 1 a)
    (hF:ActualNativeCommonFieldJetBound432 _ pf P {v:X|‖v‖<R})
    (hB:ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalBareProjectionStrongReach432 cut U rm a L hL hn r hr) P ν b):
    ∃pf':ActualNativePathField432 (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a) X,
    ∃P':ActualNativeCommonPathJetEnvelope432 (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a),
      (∀v:X,actualNativePathFieldAt432 _ pf' v=
        actualOldNativeBareInitialCutColorProjectionBank432 cut (fun e=>actualFrameExpGroup (fun c=>v (e,c))) rm 1 a)∧
      ActualNativeCommonFieldJetBound432 _ pf' P' (Metric.ball 0 R)∧
      ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalBareProjectionReach432 cut V rm a L hL hn r hr) P' ν b:=by
  subst V
  have he:{v:X|‖v‖<R}=Metric.ball 0 R:=by ext v;simp [Metric.mem_ball,dist_zero_right]
  rw [he] at hF
  exact ⟨pf,P,hAt,hF,actualNativePhysicalStrongBudgetSameReach432 _ _ ha P ν b hB⟩

theorem actualNativePhysicalBareProjectionOneStrongFieldBeforePeriod432:
    ∃R a0:ℝ,0<R∧0<a0∧∃b:ActualNativeJetTriple432,ActualNativeJetTriple432.Finite b∧
      ∀{n m:ℕ}[NeZero n][NeZero m]{T:Type}(cut:NativeSite n)(rm:Link n→List T)(a ν:ℝ),0<a→0≤ν→a+ν≤a0→
      ∀(L:ℕ)(hL:0<L)(hn:n=L*m)(r:T→NativeSite m)(hr:∀e x,x∈rm e → r x=nativeCenteredParent (m:=m) L e.1),
      let P0:=actualOldNativeBareInitialCutColorProjectionBank432 cut (fun _=>1) rm 1 a
      let R0:=actualNativePhysicalBareProjectionReach432 cut (fun _=>1) rm a L hL hn r hr
      ∃pf:ActualNativePathField432 P0 (Link n×Fin 3→ℝ),
      ∃P:ActualNativeCommonPathJetEnvelope432 P0,
        (∀v:Link n×Fin 3→ℝ,actualNativePathFieldAt432 _ pf v=
          actualOldNativeBareInitialCutColorProjectionBank432 cut (fun e=>actualFrameExpGroup (fun c=>v (e,c))) rm 1 a)∧
        ActualNativeCommonFieldJetBound432 _ pf P (Metric.ball 0 R)∧
        ActualNativePhysicalStrongJetBudget432 R0 P ν b:=by
  obtain ⟨R,a0,hR,ha0,h0,h1,h2,t0,t1,t2,d1,d2,hh0,hh1,hh2,ht0,ht1,ht2,hd1,hd2,hAll⟩:=actualNativePhysicalBareProjectionStrongFieldBeforePeriod432
  let b:=actualNativeBareProjectionJetBudgetValues432 h0 h1 h2 d1 d2 t0 t1 t2 actualOldNativeBareBlockLength432
  have hb:ActualNativeJetTriple432.Finite b:=actualNativeBareProjectionBudgetValuesFinite432 h0 h1 h2 d1 d2 t0 t1 t2 actualOldNativeBareBlockLength432 hh0.ne hh1.ne hh2.ne hd1.ne hd2.ne ht0.ne ht1.ne ht2.ne
  refine ⟨R,a0,hR,ha0,b,hb,?_⟩
  intro n m _ _ T cut rm a ν ha hν hRate L hL hn r hr
  obtain ⟨P,hF,hB⟩:=hAll cut rm a ν ha.le hν hRate L hL hn r hr
  let U0:Config n:=fun e=>actualFrameExpGroup (fun c=>(0:Link n×Fin 3→ℝ) (e,c))
  have h0:U0=(fun _=>1):=by
    funext e
    change actualFrameExpGroup (0:Fin 3→ℝ)=1
    have h:=actualFrameExpDisplacement (0:Fin 3→ℝ)
    simp only [Pi.zero_apply,abs_zero,Finset.sum_const_zero] at h
    have hz:actualFrameExp (0:Fin 3→ℝ)=1:=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (actualFrameExpGroup (0:Fin 3→ℝ))=fundamental (1:SU2)
    rw [actualFrameExpGroupMatrix,hz,fund_one]
  exact actualNativeBareProjectionReferenceSameField432 cut rm a ν L hL hn r hr U0 (fun _=>1) h0 ha R b
    (actualNativePhysicalBareProjectionReferenceField432 cut rm a) P
    (actualNativePhysicalBareProjectionReferenceFieldAt432 cut rm a) hF hB
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalStrongBudgetSameReach432
#print axioms Step17Source.Occupied.Marked.actualNativeBareProjectionReferenceSameField432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareProjectionOneStrongFieldBeforePeriod432
