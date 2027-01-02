import ActualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432
import ActualOldNativeBandProjectionPhysicalC2_432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 1600000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2

/-- Genuine original free physical band projection C² on a weak ball
chosen before L, lattice volume and period. The actual complete signed
countable projection is controlled, not a fitted or truncated matrix. -/
theorem actualOldNativeFirstW1BandProjectionPhysicalC2BeforeL432:
    ∃w:ℝ,0<w∧∀K:ℝ,0<K→∃η R:ℝ,0<η∧0<R∧R≤1∧R≤K*η/36∧
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a:ℝ,0≤a→2*a*L≤w/2→
      ∀{n:ℕ}[NeZero n]{Read:Type}(cut:NativeSite n)(rm:Link n→List Read)
      (i j:ActualOldNativeSpinSite432 n)(u v:Fin 3),
      ContDiffOn ℝ 2 (fun x:Link n×Fin 3→ℝ=>
        (actualOldNativeFirstSmoothBandProjection432 L hL (fun e=>actualFrameExpGroup (fun c=>x (e,c))) cut η K rm a).signed (i,u) (j,v))
        (Metric.ball 0 R):=by
  obtain ⟨w,B,C,hw,hB,hC,Budget,hfin,hFrame,hRest⟩:=actualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432
  refine ⟨w,hw,?_⟩
  intro K hK
  obtain ⟨η,hη,hAll⟩:=hRest K hK
  let R:=min 1 (K*η/36)
  have hR:0<R:=lt_min (by norm_num) (by positivity)
  have hR1:R≤1:=min_le_left _ _
  have hRcap:R≤K*η/36:=min_le_right _ _
  refine ⟨η,R,hη,hR,hR1,hRcap,?_⟩
  intro L hL ho h3 a ha hsmall n hn Read cut rm i j u v
  have h:=hAll L hL ho h3 a ha hsmall cut rm
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  have hFrameR:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C:=
    fun v u s hv hu=>hFrame v u s (hv.trans hR1) hu
  exact actualOldNativeBandProjectionPhysicalC2_432 F R B C hR hB hC hFrameR cut η K hη hK hRcap rm L a ha
    Budget Budget Budget Budget Budget hfin.ne hfin.ne hfin.ne hfin.ne hfin.ne
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 i j u v
#print axioms actualOldNativeFirstW1BandProjectionPhysicalC2BeforeL432
end
end Step17Source.Occupied.Marked
