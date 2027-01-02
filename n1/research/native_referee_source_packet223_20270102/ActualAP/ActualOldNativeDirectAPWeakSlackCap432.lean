import ActualOldNativeDirectAPWeakRegular432
import ActualOldNativeAPSlackCapRegular432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
theorem actualOldNativeDirectAPWeakSlackCap432:
    ∃R:ℝ,0<R∧∀{n:ℕ}[NeZero n](v:Link n×Fin 3→ℝ),‖v‖<R→
    ∀(cut:NativeSite n),
      let U:Config n:=fun e=>actualFrameExpGroup (fun c=>v (e,c))
      ‖actualOldNativeBareCutSlack432 cut U‖≤actualOldNativeBareBlockRho432 ∧
      ∀k:ℕ,actualOldNativeBareCutCappedPower432 cut U k=(actualOldNativeBareCutSlack432 cut U)^k:=by
  obtain ⟨R,hR,h⟩:=actualOldNativeDirectAPWeakRegular432
  refine ⟨R,hR,?_⟩
  intro n hn v hv cut
  let N:ℕ+:=⟨n,NeZero.pos n⟩
  let U:Config n:=fun e=>actualFrameExpGroup (fun c=>v (e,c))
  exact ⟨actualOldNativeAPSlackNormRegular432 N U cut (fun x i j _=>h v hv x i j),
    fun k=>actualOldNativeAPCappedPowerInactiveRegular432 N U cut (fun x i j _=>h v hv x i j) k⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectAPWeakSlackCap432
