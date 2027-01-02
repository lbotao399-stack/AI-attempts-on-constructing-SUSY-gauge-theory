import ActualNativePhysicalStrongHalfProjection432
import ActualNativePhysicalBandStrengthenedJetBudgetBeforeL432
import ActualOldNativePhysicalBandFieldCommonJetBound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {m:ℕ}[NeZero m]{Read:Type}
local notation "X" => (Link m×Fin 3→ℝ)
local notation "Uexp" => (fun (v:X) (e:Link m)=>actualFrameExpGroup (fun c=>v (e,c)))

def actualNativePhysicalBandProjectionEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)(B C:ℝ)(hB:0<B)(hC:0<C)
    (cut:NativeSite m)(η K:ℝ)(hη:0<η)(hK:0<K)(rm:Link m→List Read)(stride:ℕ)(a:ℝ):
    ActualNativeCommonPathJetEnvelope432 (actualOldNativeBandProjection432 F (fun _=>1) cut η K rm stride a):=
  actualNativeHalfProjectionEnvelope432
    (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
    (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
    (actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm stride a)
    (actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm stride a)

def actualNativePhysicalBandProjectionField432(F:LiftVector→Fin 4→Fin 4→ℂ)(cut:NativeSite m)(η K:ℝ)
    (rm:Link m→List Read)(stride:ℕ)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBandProjection432 F (fun _=>1) cut η K rm stride a) X:=
  actualNativeHalfProjectionField432
    (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
    (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a)
    (actualOldNativeBandTransportPathField432 F cut rm stride a)
    (actualOldNativeBandErrorPathField432 F cut η K rm stride a)

theorem actualNativePhysicalBandProjectionFieldAt432(F:LiftVector→Fin 4→Fin 4→ℂ)(cut:NativeSite m)(η K:ℝ)
    (rm:Link m→List Read)(stride:ℕ)(a:ℝ)(x:X):
    actualNativePathFieldAt432 (actualOldNativeBandProjection432 F (fun _=>1) cut η K rm stride a)
      (actualNativePhysicalBandProjectionField432 F cut η K rm stride a) x=
    actualOldNativeBandProjection432 F (Uexp x) cut η K rm stride a:=by
  change actualNativePathFieldAt432 (actualNativeHalfProjectionPath432
    (actualOldNativeBandTransport432 F (fun _=>1) cut rm stride a)
    (actualOldNativeBandError432 F (fun _=>1) cut η K rm stride a))
    (actualNativeHalfProjectionField432 _ _ (actualOldNativeBandTransportPathField432 F cut rm stride a)
      (actualOldNativeBandErrorPathField432 F cut η K rm stride a)) x=_
  rw [actualNativeHalfProjectionFieldAt432]
  rfl

theorem actualNativePhysicalBandProjectionFieldBound432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (cut:NativeSite m)(η K:ℝ)(hη:0<η)(hK:0<K)(hRcap:R≤K*η/36)
    (rm:Link m→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualNativeCommonFieldJetBound432 (actualOldNativeBandProjection432 F (fun _=>1) cut η K rm stride a)
      (actualNativePhysicalBandProjectionField432 F cut η K rm stride a)
      (actualNativePhysicalBandProjectionEnvelope432 F B C hB hC cut η K hη hK rm stride a) (Metric.ball (0:X) R):=
  actualNativeHalfProjectionFieldBound432 _ _ _ _ _ _ _
    (actualOldNativeBandTransportFieldCommonJetBound432 F R B C hB hC hFrame cut rm stride a ha)
    (actualOldNativeBandErrorFieldCommonJetBound432 F R B C hB hC hFrame cut η K hη hK hRcap rm stride a ha)

theorem actualNativePhysicalBandProjectionStrongFieldBeforeL432:
    ∃(w B C:ℝ),∃hw:0<w,∃hB:0<B,∃hC:0<C,∃Budget:ℝ≥0∞,Budget<∞∧
      ∀K:ℝ,∀hK:0<K,∃η R:ℝ,∃hη:0<η,0<R∧R≤1∧R≤K*η/36∧
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a ν:ℝ,0≤a→0≤ν→2*(a+ν)*L≤w/2→
      ∀{m:ℕ}[NeZero m]{Read:Type}(cut:NativeSite m)(rm:Link m→List Read)
      (r:Read→NativeSite m)(hR:∀e x,x∈rm e → r x=toNativeSite e.1),
      let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
      let H:=actualOldNativeBandProjection432 F (fun _=>1) cut η K rm L a
      let P:=actualNativePhysicalBandProjectionEnvelope432 F B C hB hC cut η K hη hK rm L a
      let RH:=actualNativePhysicalBandProjectionReach432 F (fun _=>1) cut η K rm L hL a r hR
      ActualNativeCommonFieldJetBound432 H (actualNativePhysicalBandProjectionField432 F cut η K rm L a) P (Metric.ball (0:Link m×Fin 3→ℝ) R) ∧
      ActualNativePhysicalStrongJetBudget432 RH P ν (actualNativePhysicalHalfProjectionJetBudget432 (Budget,Budget,Budget) Budget Budget):=by
  obtain ⟨w,B,C,hw,hB,hC,Budget,hfin,hFrame,hAll⟩:=actualNativePhysicalBandStrengthenedJetBudgetBeforeL432
  refine ⟨w,B,C,hw,hB,hC,Budget,hfin,?_⟩
  intro K hK
  obtain ⟨η,hη,hAll'⟩:=hAll K hK
  let R:=min 1 (K*η/36)
  have hR:0<R:=lt_min (by norm_num) (by positivity)
  have hR1:R≤1:=min_le_left _ _
  have hRcap:R≤K*η/36:=min_le_right _ _
  refine ⟨η,R,hη,hR,hR1,hRcap,?_⟩
  intro L hL ho h3 a ν ha hν hw' m _ Read cut rm r hr
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  obtain ⟨hh,he⟩:=hAll' L hL ho h3 a ν hν (by positivity) hw' cut rm r hr
  have hFrameR:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C:=
    fun v u s hv hu=>hFrame v u s (hv.trans hR1) hu
  exact ⟨actualNativePhysicalBandProjectionFieldBound432 F R B C hB hC hFrameR cut η K hη hK hRcap rm L a ha,
    actualNativePhysicalStrongHalfProjection432 _ _ _ _ ν (Budget,Budget,Budget) Budget Budget hh he⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandProjectionFieldAt432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandProjectionFieldBound432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandProjectionStrongFieldBeforeL432
