import ActualOldNativeBareDirectHTDUniform432
import ActualNativeBareProjectionEvaluatedBudget432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Topology
open Set
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2

/-- Full original bare signed projection on the actual direct physical
weak chart, all periods. The actual H/T/D source budgets, genuine cap
inactivity, fixed k and complete grouped sign sequence determine every
coefficient and derivative; no numerical source is fitted. -/
theorem actualOldNativeBareDirectProjectionUniformC2Budget432:
    ∃R a0:ℝ,0<R∧0<a0∧∃B0 B1 B2:ℝ≥0∞,B0<∞∧B1<∞∧B2<∞∧
    ∀{n:ℕ}[NeZero n]{Read:Type}(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ),0≤a→a≤a0→
    let f:=fun (i j:ActualOldNativeSpinSite432 n×Fin 3)(v:Link n×Fin 3→ℝ)=>
      (actualOldNativeBareInitialCutColorProjectionBank432 cut (fun e=>actualFrameExpGroup (fun c=>v (e,c))) rm 1 a).signed i j
    (∀i j,ContDiffOn ℝ 2 (f i j) (Metric.ball 0 R))∧
    (∀x:Link n×Fin 3→ℝ,‖x‖<R→
      (∀i,∑'j,ENNReal.ofReal ‖f i j x‖≤B0)∧
      (∀j,∑'i,ENNReal.ofReal ‖f i j x‖≤B0)∧
      (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1)∧
      (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (f i j) x‖≤B1)∧
      (∀i,∑'j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2)∧
      (∀j,∑'i,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (f i j)) x‖≤2*B2)):=by
  obtain ⟨R,a0,hR,ha0,h0,h1,h2,t0,t1,t2,d1,d2,hh0,hh1,hh2,ht0,ht1,ht2,hd1,hd2,hAll⟩:=actualOldNativeBareDirectHTDUniform432
  let k:=actualOldNativeBareBlockLength432
  let V:=actualNativeBareProjectionJetBudgetValues432 h0 h1 h2 d1 d2 t0 t1 t2 k
  have hFin:=actualNativeBareProjectionBudgetValuesFinite432 h0 h1 h2 d1 d2 t0 t1 t2 k hh0.ne hh1.ne hh2.ne hd1.ne hd2.ne ht0.ne ht1.ne ht2.ne
  refine ⟨R,a0,hR,ha0,V.1,V.2.1,V.2.2,lt_top_iff_ne_top.mpr hFin.1,lt_top_iff_ne_top.mpr hFin.2.1,lt_top_iff_ne_top.mpr hFin.2.2,?_⟩
  intro n hn Read cut rm a ha ha'
  obtain ⟨B⟩:=hAll cut rm a ha ha'
  let X:=Link n×Fin 3→ℝ
  let H:=actualOldNativeBareDirectHShape432 cut rm a
  let D:=actualOldNativeBareDirectDShape432 cut rm a
  let T:=actualOldNativeBareDirectTShape432 cut rm a
  let hf:=actualOldNativeBareDirectHField432 cut rm a
  let df:=actualOldNativeBareDirectDField432 cut rm a
  let tf:=actualOldNativeBareDirectTField432 cut rm a
  let A:=actualNativeBareProjectionPath432 H D T k
  let F:=actualNativeBareProjectionField432 H D T hf df tf k
  let P:=actualNativeBareProjectionEnvelope432 H D T B.H B.D B.T k
  let s:=Metric.ball (0:X) R
  have hsEq:{v:X|‖v‖<R}=s:=by ext v; simp [s,Metric.mem_ball,dist_zero_right]
  have hF:=actualNativeBareProjectionFieldBound432 H D T hf df tf B.H B.D B.T {v:X|‖v‖<R} k B.Hfield B.Dfield B.Tfield
  rw [hsEq] at hF
  have hPrice:=actualNativeBareProjectionBudget432 H D T B.H B.D B.T h0 h1 h2 d1 d2 t0 t1 t2 k B.H0 B.H1 B.H2 B.D0 B.D1 B.D2 B.T0 B.T1 B.T2
  have hH:∀i j p,1≤H.weight i j p:=by
    intro i j p
    dsimp [H,actualOldNativeBareDirectHShape432,actualOldNativeBarePhysicalBlockBank432]
    apply Real.one_le_exp;positivity
  have hD:∀i j p,1≤D.weight i j p:=by
    intro i j p
    dsimp [D,actualOldNativeBareDirectDShape432,actualOldNativeBarePhysicalBlockBank432]
    apply Real.one_le_exp;positivity
  have hT:∀i j p,1≤T.weight i j p:=by
    intro i j p
    dsimp [T,actualOldNativeBareDirectTShape432,actualOldNativeBarePhysicalBlockBank432]
    apply Real.one_le_exp;positivity
  have hW:=actualNativeBareProjectionWeight432 H D T hH hD hT k
  have heq:(fun (i j:ActualOldNativeSpinSite432 n×Fin 3)(y:X)=>∑'p:A.Path i.1 j.1,F i.1 j.1 p y i.2 j.2)=
    (fun (i j:ActualOldNativeSpinSite432 n×Fin 3)(y:X)=>(actualOldNativeBareInitialCutColorProjectionBank432 cut (fun e=>actualFrameExpGroup (fun c=>y (e,c))) rm 1 a).signed i j):=by
    funext i j y
    change (actualNativePathFieldAt432 A F y).signed i j=_
    dsimp only [A,F]
    rw [actualNativeBareProjectionFieldAt432]
    rfl
  have hC:∀i j:ActualOldNativeSpinSite432 n×Fin 3,ContDiffOn ℝ 2 (fun y:X=>∑'p:A.Path i.1 j.1,F i.1 j.1 p y i.2 j.2) s:=by
    intro i j
    exact actualNativeCommonPathEntryC2Receiver432 A P F s Metric.isOpen_ball (convex_ball (0:X) R).isPreconnected
      0 (Metric.mem_ball_self hR) hF.smooth hW V.1 V.2.1 V.2.2 hFin.1 hFin.2.1 hFin.2.2 hPrice.1 hPrice.2.1 hPrice.2.2 hF.value hF.first hF.second i.1 j.1 i.2 j.2
  refine ⟨heq ▸ hC,?_⟩
  intro x hx
  have hx':x∈s:=by simpa [s,Metric.mem_ball,dist_zero_right] using hx
  have h:=actualNativeCommonPathEvaluatedDerivativeBudget432 A F P s Metric.isOpen_ball (convex_ball (0:X) R).isPreconnected
    0 (Metric.mem_ball_self hR) hF hW V.1 V.2.1 V.2.2 hFin.1 hFin.2.1 hFin.2.2 hPrice.1 hPrice.2.1 hPrice.2.2 x hx'
  exact heq ▸ h
#print axioms actualOldNativeBareDirectProjectionUniformC2Budget432
end
end Step17Source.Occupied.Marked
