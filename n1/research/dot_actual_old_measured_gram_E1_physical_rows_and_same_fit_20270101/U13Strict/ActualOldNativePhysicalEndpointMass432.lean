import ActualOldNativeActualWeakPhysicalEntry432
import ActualOldNativeEndpointIndicatorPrice432

/-! The actual physical endpoint counting on the complete lifted
cover. Every fixed signed same-level lift has a unique source
or target; the actual registered mixed coarse/fine fibers have
cardinal 36 and at most 36 L^4, respectively. No new graph or
independent physical law. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def actualOldNativeLiftGeom432(η:ℝ):ℝ:=((1+Real.exp (-η))/(1-Real.exp (-η)))^4

theorem actualOldNativeExpLiftMass432(η K:ℝ)(hη:0<η):
    (∑'z:LiftVector,K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))=
      K*actualOldNativeLiftGeom432 η:=by
  rw [tsum_mul_left]
  exact congrArg (K*·) (actualA0FixedLiftMassExact432 η hη)

theorem actualOldNativeWeakProfileMass432(η K A B δ:ℝ)(r:ℕ)(hη:0<η):
    (∑'z:LiftVector,actualOldNativeWeakProfile432 η K A B δ r z)=
      2*K*(δ*(2*A/η+B)+Real.exp (-(η/2)*((r:ℝ)-B)/A))*actualOldNativeLiftGeom432 (η/2):=
  actualOldNativeExpLiftMass432 (η/2) _ (by positivity)

theorem actualOldNativeSameLevelEndpointsCard432 {n:ℕ}[NeZero n]{E:Type}[Fintype E]
    (x:Site n)(z:LiftVector):
    ((Finset.univ:Finset (Site n×E)).filter
      (fun y=>endSigned x (canonicalRoute z)=y.1)).card≤Fintype.card E:=by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd (fun _ _=>Finset.mem_univ _)
  intro p hp q hq he
  exact Prod.ext ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2) he

theorem actualOldNativeSameLevelSourcesCard432 {n:ℕ}[NeZero n]{E:Type}[Fintype E]
    (y:Site n)(z:LiftVector):
    ((Finset.univ:Finset (Site n×E)).filter
      (fun x=>endSigned x.1 (canonicalRoute z)=y)).card≤Fintype.card E:=by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd (fun _ _=>Finset.mem_univ _)
  intro p hp q hq he
  apply Prod.ext _ he
  have hh: endSigned p.1 (canonicalRoute z)=endSigned q.1 (canonicalRoute z):=
    (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  simpa [actualGaugeReverseEnd] using congrArg (fun x:Site n=>endSigned x (reverseGaugeRoute (canonicalRoute z))) hh

theorem actualOldNativeSameLevelRowIndicatorMass432 {n:ℕ}[NeZero n]{E:Type}[Fintype E]
    (x:Site n)(h:LiftVector→ℝ)(hs:Summable h)(h0:∀z,0≤h z):
    (∑y:Site n×E,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then h z else 0)≤
      (Fintype.card E:ℝ)*∑'z:LiftVector,h z:=
  actualOldNativeEndpointIndicatorPrice432 h hs h0
    (fun (y:Site n×E) z=>endSigned x (canonicalRoute z)=y.1) (Fintype.card E) (actualOldNativeSameLevelEndpointsCard432 (E:=E) x)

theorem actualOldNativeSameLevelColumnIndicatorMass432 {n:ℕ}[NeZero n]{E:Type}[Fintype E]
    (y:Site n)(h:LiftVector→ℝ)(hs:Summable h)(h0:∀z,0≤h z):
    (∑x:Site n×E,∑'z:LiftVector,if endSigned x.1 (canonicalRoute z)=y then h z else 0)≤
      (Fintype.card E:ℝ)*∑'z:LiftVector,h z:=
  actualOldNativeEndpointIndicatorPrice432 h hs h0
    (fun (x:Site n×E) z=>endSigned x.1 (canonicalRoute z)=y) (Fintype.card E) (actualOldNativeSameLevelSourcesCard432 (E:=E) y)

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeMixedRowIndicatorMass432(step:ActualOrdinaryHistoryStep)
    (x:Site N.val)(h:LiftVector→ℝ)(hs:Summable h)(h0:∀z,0≤h z):
    (∑y:Site M.val×HistDoubledTwo×Fin 3,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y.1 then h z else 0)≤
      36*∑'z:LiftVector,h z:=by
  have h1:=actualOldNativeEndpointIndicatorPrice432 h hs h0
    (fun (y:Site M.val×HistDoubledTwo×Fin 3) z=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y.1) 36 (by
      intro z
      simp_rw [actualOldNativeRegisteredMfNativeCellHit432 step]
      rw [actualOldRawRegisteredPhysicalCoarseFiberCard432,actualOldNativeRegisteredMfPhysicalFibreCard432])
  exact_mod_cast h1

theorem actualOldNativeMixedColumnIndicatorMass432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (y:Site M.val)(h:LiftVector→ℝ)(hs:Summable h)(h0:∀z,0≤h z):
    (∑x:Site N.val×HistDoubledTwo×Fin 3,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x.1) z y then h z else 0)≤
      (36*(step.L:ℝ)^4)*∑'z:LiftVector,h z:=by
  have hh:=actualOldNativeEndpointIndicatorPrice432 h hs h0 
    (fun x:Site N.val×HistDoubledTwo×Fin 3=>fun z=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x.1) z y)
    (step.L^4*36) (by
      intro z
      simp_rw [actualOldNativeRegisteredMfNativeCellHit432 step]
      rw [←actualOldNativeRegisteredMfPhysicalFibreCard432]
      exact actualOldRawRegisteredPhysicalFineFiberCard432 step hNM y z)
  refine hh.trans_eq ?_
  push_cast
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameLevelColumnIndicatorMass432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedColumnIndicatorMass432
