import ActualOldNativeFirstW1BandProjectionPhysicalC2BeforeL432
import ActualNativeCommonPathEvaluatedDerivativeBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 1800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2

/-- Uniform numerical complete evaluated original H matrix row and
column derivative prices on one weak physical ball before L/period.
The actual evaluated coefficients are not surrogates and the path
bounds pay every occurrence of each differentiated label. -/
theorem actualOldNativeFirstW1BandEvaluatedDerivativeBudgetBeforeL432:
    ∃w:ℝ,0<w∧∃B0 B1 B2:ℝ≥0∞,B0<∞∧B1<∞∧B2<∞∧
      ∀K:ℝ,0<K→∃η R:ℝ,0<η∧0<R∧R≤1∧R≤K*η/36∧
      ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→∀a:ℝ,0≤a→2*a*L≤w/2→
      ∀{n:ℕ}[NeZero n]{Read:Type}(cut:NativeSite n)(rm:Link n→List Read)
      (x:Link n×Fin 3→ℝ),‖x‖<R→
      let f:=fun (i j:ActualOldNativeSpinSite432 n×Fin 3)(y:Link n×Fin 3→ℝ)=>
        (actualOldNativeFirstSmoothBandProjection432 L hL (fun e=>actualFrameExpGroup (fun c=>y (e,c))) cut η K rm a).signed i j
      (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤B0) ∧
      (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤B0) ∧
      (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1) ∧
      (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1) ∧
      (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2) ∧
      (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2):=by
  obtain ⟨w,B,C,hw,hB,hC,q,hq,hFrame,hRest⟩:=actualOldNativeFirstW1CommonCoarseBandJetBudgetBeforeL432
  let t:=ENNReal.ofReal ‖(1/2:ℂ)‖
  let B0:=t*(1+q*2)
  let B1:=t*(0+(q*2+q*(2*(4*q))))
  let B2:=t*(0+(q*2+2*(q*(2*(4*q)))+q*(2*(4*q+32*q^2))))
  have h0:B0<∞:=by dsimp [B0,t];finiteness
  have h1:B1<∞:=by dsimp [B1,t];finiteness
  have h2:B2<∞:=by dsimp [B2,t];finiteness
  refine ⟨w,hw,B0,B1,B2,h0,h1,h2,?_⟩
  intro K hK
  obtain ⟨η,hη,hAll⟩:=hRest K hK
  let R:=min 1 (K*η/36)
  have hR:0<R:=lt_min (by norm_num) (by positivity)
  have hR1:R≤1:=min_le_left _ _
  have hRcap:R≤K*η/36:=min_le_right _ _
  refine ⟨η,R,hη,hR,hR1,hRcap,?_⟩
  intro L hL ho h3 a ha hsmall n hn Read cut rm x hx
  let X:=Link n×Fin 3→ℝ
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  let T:=actualOldNativeBandTransport432 F (fun _=>1) cut rm L a
  let E:=actualOldNativeBandError432 F (fun _=>1) cut η K rm L a
  let f:=actualOldNativeBandTransportPathField432 F cut rm L a
  let g:=actualOldNativeBandErrorPathField432 F cut η K rm L a
  let P:=actualOldNativeBandTransportCommonJetEnvelope432 F B C hB hC cut rm L a
  let Q:=actualOldNativeBandErrorCommonJetEnvelope432 F B C hB hC cut η K hη hK rm L a
  let H:=actualNativeHalfProjectionPath432 T E
  let HF:=actualNativeHalfProjectionField432 T E f g
  let HP:=actualNativeHalfProjectionEnvelope432 T E P Q
  let s:=Metric.ball (0:X) R
  have hFrameR:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C:=
    fun v u s hv hu=>hFrame v u s (hv.trans hR1) hu
  let hf:=actualOldNativeBandTransportFieldCommonJetBound432 F R B C hB hC hFrameR cut rm L a ha
  let hg:=actualOldNativeBandErrorFieldCommonJetBound432 F R B C hB hC hFrameR cut η K hη hK hRcap rm L a ha
  have hF:=actualNativeHalfProjectionFieldBound432 T E f g P Q s hf hg
  have hAW:∀i j p,1≤T.weight i j p:=by
    intro i j p
    dsimp [T,actualOldNativeBandTransport432]
    apply Real.one_le_exp
    positivity
  have hEW:∀i j p,1≤E.weight i j p:=by
    intro i j p
    dsimp [E,actualOldNativeBandError432]
    apply Real.one_le_exp
    positivity
  have h:=hAll L hL ho h3 a ha hsmall cut rm
  have hPrice:=actualNativeHalfProjectionBudget432 T E P Q q q q q q h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have hx':x∈s:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
  have hactual:=actualNativeCommonPathEvaluatedDerivativeBudget432 H HF HP s Metric.isOpen_ball (convex_ball (0:X) R).isPreconnected
    0 (Metric.mem_ball_self hR) hF (actualNativeHalfProjectionWeight432 T E hAW hEW) B0 B1 B2 h0.ne h1.ne h2.ne hPrice.1 hPrice.2.1 hPrice.2.2 x hx'
  have heq:(fun (i j:ActualOldNativeSpinSite432 n×Fin 3)(y:X)=>∑'p:H.Path i.1 j.1,HF i.1 j.1 p y i.2 j.2)=
      (fun (i j:ActualOldNativeSpinSite432 n×Fin 3)(y:X)=>
        (actualOldNativeFirstSmoothBandProjection432 L hL (fun e=>actualFrameExpGroup (fun c=>y (e,c))) cut η K rm a).signed i j):=by
    funext i j y
    change (actualNativePathFieldAt432 H HF y).signed i j=_
    dsimp only [H,HF]
    rw [actualNativeHalfProjectionFieldAt432]
    rfl
  exact heq ▸ hactual
#print axioms actualOldNativeFirstW1BandEvaluatedDerivativeBudgetBeforeL432
end
end Step17Source.Occupied.Marked
