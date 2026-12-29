import Lean
import Compatibility
open Lean Elab Command

set_option maxHeartbeats 40000000
/- Report declaration-value references in the replayed project.
A theorem contributes its proof term. The reader runs after the
isolated build and creates no declarations in the proof root. -/
run_cmd do
  let env ← getEnv
  let some original := env.find? `XuGap.MultipletChart.gap_from_continuum
    | throwError "official target missing"
  let some checked := env.find? `XuGap.NativeSchwartz.CompositionReview.official_signature
    | throwError "signature check missing"
  unless original.type.eqv checked.type do throwError "different elaborated signature"
  let mut seen : NameSet := {}
  let mut todo : List Name := [`XuGap.NativeSchwartz.gap_from_continuum_currents,
    `XuGap.NativeSchwartz.physical_of_tensors,
    `XuGap.NativeSchwartz.gap_of_weak_chart,
    `XuGap.NativeSchwartz.current_limit_iff,
    `XuGap.MultipletChart.gap_from_continuum,
    `XuGap.NativeSchwartz.CompositionReview.official_signature,
    `XuGap.NativeSchwartz.CompositionReview.component_check]
  let internal := fun (n : Name) => match env.getModuleIdxFor? n with
    | none => false
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      (`XuGap).isPrefixOf m || (`D4Bridge).isPrefixOf m ||
        (`LocalBounds).isPrefixOf m || m == `ChiralRootDescent ||
        m == `MassGapBootstrap || m == `Compatibility
  for _ in [:1000000] do
    let n :: ns := todo | break
    todo := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing declaration {n}"
    let some ix := env.getModuleIdxFor? n | throwError "missing source for {n}"
    let m := env.header.moduleNames[ix.toNat]!
    let refs := match ci.value? with
      | some v => v.getUsedConstants
      | none => #[]
    let next := refs.filter internal
    IO.println s!"{m}\t{n}\t{String.intercalate "\t" (next.toList.map toString)}"
    todo := next.toList ++ todo
  unless todo.isEmpty do throwError "dependency bound exhausted"
