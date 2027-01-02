import ActualOldNativeLiteralStationaryStageEnvelope432
import ActualOldNativeLiteralT0JointStageAdmission432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Filter Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- The actual fixed-stage T0 joint geometric and Taylor admissions, with
both widths specialized to the very same original stationary row record.
No independent t or tc function remains. The literal selector and
before-L scalar conditions are supplied by the separate preselector theorem. -/
noncomputable abbrev actualOldNativeLiteralStationaryT0JointAdmission432 :=
  fun (step:ActualOrdinaryHistoryStep) (bf bc Rsel δF δQ δ Wth cchart cfrozen dchart:ℝ)
    (hF:0<δF)(hQ:0<δQ)(hd:0<dchart) =>
  let ell:=11*Real.log (step.L:ℝ)/(3*Real.pi^2)
  let v:=fun s:ℝ=>actualOldNativeLiteralStationaryRows432 step.L bf bc Rsel (Real.exp s-ell)
  have hs:=actualOldNativeLiteralStationaryStageEnvelope432 step.L (by have hh:=step.hL; omega) bf bc Rsel
  have ht:∀ᶠ s in atTop,0≤(v s).t ∧ (v s).t≤1*Real.exp (-s/2)*Real.exp ((Real.log s)^2):=by
    filter_upwards [hs] with s h
    exact ⟨h.2.2.1.le,by simpa only [one_mul] using h.2.1.le⟩
  have htc:∀ᶠ s in atTop,0≤(v s).tc∧(v s).tc≤2*(v s).t:=by
    filter_upwards [hs] with s h
    exact ⟨h.2.2.2.1.le,h.2.2.2.2.1⟩
  actualOldNativeLiteralT0JointStageAdmission432 step (fun s=>(v s).t) (fun s=>(v s).tc)
    1 δF δQ δ Wth cchart cfrozen dchart (by norm_num) hF hQ hd ht htc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralStationaryT0JointAdmission432
