-- SPDX-License-Identifier: Apache-2.0
import OctoberAdvertisedRootsAudit
import OctoberDeterminantChannels
import OctoberStationaryConstruction

namespace OctoberRecovery.StationaryAncestry
open Lean Elab Command

def lower : List (Name × Name) := [
  (``OctoberRecovery.Stationary.haloRate, ``YM.Stationary.haloRate),
  (``OctoberRecovery.Stationary.momentum_pole, ``YM.Stationary.poleSpin),
  (``OctoberRecovery.Stationary.pouring, ``YM.Stationary.pouring)]

/- Follow the substituted kernel declarations from the single public theorem
    and preserve a dependency path to each of the three stationary results. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let pairs := AdvertisedRoots.pairs ++ AdvertisedRoots.committee ++ lower
  let substitutions := Std.HashMap.ofList (pairs.map Prod.swap)
  let root := ``YangMills.jointExistence
  let targets := lower.map Prod.snd
  let mut parent : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert root root
  let mut queue := #[root]
  let mut next := 0
  while next < queue.size && !(targets.all parent.contains) do
    let n := queue[next]!
    next := next + 1
    let some ci := kernel.find? n | throwError "Missing declaration {n}"
    let some mid := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    let m := env.header.modules[mid.toNat]!.module
    if ([`Init,`Std,`Lean,`Mathlib,`Lake,`Batteries,`Qq,`Aesop,`ProofWidgets,
        `Plausible,`ImportGraph,`LeanSearchClient].any (·.isPrefixOf m)) then continue
    let ci ← match substitutions[n]? with
      | none => pure ci
      | some alt => do
        let .thmInfo t := ci | throwError "Expected a theorem at {n}"
        pure (.thmInfo {t with value := mkConst alt (t.levelParams.map Level.param)})
    for name in ProofGraph.references ci do
      if parent.contains name then continue
      parent := parent.insert name n
      queue := queue.push name
  for target in targets do
    unless parent.contains target do throwError "{target} is absent from the substituted public theorem"
    let mut path := [target]
    let mut n := target
    while n != root do
      n := parent[n]!
      path := n :: path
    liftIO <| IO.println s!"STATIONARY_PATH {String.intercalate " > " (path.map toString)}"

end OctoberRecovery.StationaryAncestry
