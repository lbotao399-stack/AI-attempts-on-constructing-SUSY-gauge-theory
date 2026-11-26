-- SPDX-License-Identifier: Apache-2.0
import OctoberJointStationaryReplay
import OctoberAbsoluteIntegral

namespace OctoberRecovery.RunAcceptance
open Lean Elab Command Meta

/-- Two further selected theorem bodies in the completed source-built replay. -/
def lower : List (Name × Name) := [
  (``OctoberRecovery.source_run_selection, ``YM.Independent.constructionRun),
  (``OctoberRecovery.accepted_from_source_witness, ``YMReview.Acceptance.accepted_of_source)]

/-- The existing nineteen headlines, three stationary auxiliaries and the
three additional lower suppliers, in their cumulative replay order. -/
def allPairs : List (Name × Name) := AdvertisedRoots.pairs ++ AdvertisedRoots.committee ++
  StationaryAncestry.lower ++ lower ++
  [(``OctoberRecovery.Stationary.absoluteGeode, ``YM.Stationary.absoluteGeode)]

private def owner (env : Environment) (n : Name) : Except String Name := do
  let some i := env.getModuleIdxFor? n | throw s!"Missing owner of {n}"
  return env.header.modules[i.toNat]!.module

/-- A declaration may have multiple serialized owners. The module-index map
retains the first owner, while the effective constant map chooses a subsuming
record. Join all owners before pruning. -/
private def duplicates (env : Environment) : Except String (List (Name × Name)) := do
  let mut result : List (Name × Name) := []
  for h : i in [:env.header.modules.size] do
    let m := env.header.modules[i].module
    for n in env.header.moduleData[i]!.constNames do
      let first ← owner env n
      if first != m then result := (m, first) :: (first, m) :: result
  return result

/-- Retain the reverse-import closure of the targets, including every synthetic
module edge introduced by a substituted theorem body. Verify the closure
explicitly before discarding any other supplier. -/
private def needed (env : Environment) (targets : List Name) (subs joined : List (Name × Name)) :
    Except String NameSet := do
  let mut keep : NameSet := {}
  for n in targets do keep := keep.insert (← owner env n)
  let mut changes := true
  let synthetic ← subs.mapM fun (alt, orig) => do return (← owner env alt, ← owner env orig)
  let shifts := joined ++ synthetic
  while changes do
    changes := false
    for (a,o) in shifts do
      if keep.contains a && !keep.contains o then
        keep := keep.insert o
        changes := true
    for h : i in [:env.header.modules.size] do
      let m := env.header.modules[i].module
      if !keep.contains m && env.header.moduleData[i]!.imports.any (fun imp => keep.contains imp.module) then
        keep := keep.insert m
        changes := true
  for h : i in [:env.header.modules.size] do
    if !keep.contains env.header.modules[i].module &&
        env.header.moduleData[i]!.imports.any (fun imp => keep.contains imp.module) then
      throw "Missing import ancestor"
  for (a,o) in shifts do
    if keep.contains a && !keep.contains o then throw "Missing substitution ancestor"
  return keep

/-- Effective, target-relevant kernel declaration graph for one substitution.
Routes through declaration types and opaque bodies are retained as in the
replacement kernel driver. -/
private def graph (env : Environment) (roots targets : List Name) (pairs joined : List (Name × Name)) :
    Except String (Std.HashMap Name (List Name) × Nat) := do
  let kernel := env.checked.get
  let keep ← needed env targets pairs joined
  let substitutions := Std.HashMap.ofList (pairs.map Prod.swap)
  let mut pending := roots.toArray
  let mut done : NameHashSet := {}
  let mut readers : Std.HashMap Name (List Name) := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if done.contains n then continue
    done := done.insert n
    if !keep.contains (← owner env n) then continue
    let some ci := kernel.find? n | throw s!"Missing declaration {n}"
    let ci ← match substitutions[n]? with
      | none => pure ci
      | some alt => do
        let .thmInfo t := ci | throw s!"Expected theorem {n}"
        pure (.thmInfo {t with value := mkConst alt (t.levelParams.map Level.param)})
    for dep in ProofGraph.references ci do
      if !keep.contains (← owner env dep) then continue
      readers := readers.alter dep (fun s => some (n :: s.getD []))
      if !done.contains dep then pending := pending.push dep
  return (readers,done.size)

private def paths (readers : Std.HashMap Name (List Name)) (supplier : Name) (avoid : Option Name) :
    Std.HashMap Name Name := Id.run do
  let mut parent := ({} : Std.HashMap Name Name).insert supplier supplier
  let mut q := #[supplier]
  let mut i := 0
  while i < q.size do
    let n := q[i]!
    i := i+1
    for p in readers.getD n [] do
      if !parent.contains p && avoid != some p then
        parent := parent.insert p n
        q := q.push p
  return parent

private def record (mode : String) (env : Environment) (roots : List Name)
    (pairs joined : List (Name × Name)) : CommandElabM Unit := do
  let targets := lower.flatMap fun (r,o) => [r,o]
  let graph ← match graph env roots targets pairs joined with
    | .ok g => pure g
    | .error e => throwError "{e}"
  for target in targets do
    let parent := paths graph.1 target none
    for root in roots do
      if !parent.contains root then
        logInfo m!"SUPPLIER_ABSENT {mode} {root} {target}"
      else
        let mut path := #[root]
        let mut n := root
        while n != target do
          n := parent[n]!
          path := path.push n
        logInfo m!"SUPPLIER_PATH {mode} {root} {target} {String.intercalate " > " (path.toList.map toString)}"
  for (replacement, original) in lower do
    let parent := paths graph.1 replacement (some original)
    for root in roots do
      if !parent.contains root then
        logInfo m!"BYPASS_ABSENT {mode} {root} {replacement}"
      else
        let mut path := #[root]
        let mut n := root
        while n != replacement do
          n := parent[n]!
          path := path.push n
        logInfo m!"BYPASS_PATH {mode} {root} {replacement} {String.intercalate " > " (path.toList.map toString)}"
  logInfo m!"SUPPLIER_GRAPH {mode} relevant_declarations={graph.2}"

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let base := AdvertisedRoots.pairs ++ AdvertisedRoots.committee
  let existing := base ++ StationaryAncestry.lower
  let roots := base.map Prod.snd
  for (alt,orig) in lower ++ [(``OctoberRecovery.Stationary.absoluteGeode, ``YM.Stationary.absoluteGeode)] do
    liftTermElabM do
      let a ← getConstInfo alt
      let b ← getConstInfo orig
      let expected := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
      unless a.levelParams.length == b.levelParams.length && (← isDefEq a.type expected) do
        throwError "Supplier type differs at {alt}"
      let axioms ← collectAxioms alt
      unless axioms.all ([`propext,`Quot.sound,`Classical.choice] : List Name).contains do
        throwError "Invalid supplier axiom at {alt}"
  let joined ← match duplicates env with
    | .ok edges => pure edges
    | .error e => throwError "{e}"
  record "submitted" env roots [] joined
  record "replaced22" env roots existing joined
  record "replaced24" env roots (existing ++ lower) joined
  record "replaced25" env roots allPairs joined

end OctoberRecovery.RunAcceptance
