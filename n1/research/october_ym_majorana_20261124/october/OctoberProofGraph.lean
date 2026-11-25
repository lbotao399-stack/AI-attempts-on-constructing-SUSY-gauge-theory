-- SPDX-License-Identifier: Apache-2.0
import Lean
import Lean.Util.FoldConsts

namespace OctoberRecovery.ProofGraph
open Lean

/-- Lean's constant fold visits a projection receiver but omits the name of
    its structure. Include any such names absent from the ordinary fold. -/
private partial def projectionOwners (e : Expr) (seen : NameSet) : NameSet :=
  match e.find? (fun
    | .proj n _ _ => !seen.contains n
    | _ => false) with
  | some (.proj n _ _) => projectionOwners e (seen.insert n)
  | _ => seen

/-- Kernel names in types, bodies (including opaque bodies), projection
    heads, mutual inductive blocks, constructors and recursor reduction rules. -/
def references (ci : ConstantInfo) : NameSet := Id.run do
  let mut names := projectionOwners ci.type ci.getUsedConstantsAsSet
  if let some value := ci.value? (allowOpaque := true) then
    names := projectionOwners value names
  match ci with
  | .inductInfo info =>
    for n in info.all do names := names.insert n
    for n in info.ctors do names := names.insert n
  | .ctorInfo info => names := names.insert info.induct
  | .recInfo info =>
    for n in info.all do names := names.insert n
    for rule in info.rules do
      names := names.insert rule.ctor ++ rule.rhs.getUsedConstantsAsSet
      names := projectionOwners rule.rhs names
  | _ => pure ()
  return names

structure Reverse where
  readers : Std.HashMap Name (List Name)
  declarations : Nat
  edges : Nat

/-- Inspect every reachable effective declaration in the private kernel
    environment, independent of the module that first introduced its name. -/
def build (env : Environment) (roots : List Name) : Except String Reverse := do
  let kernel := (env.setExporting false).checked.get
  let todo := roots.eraseDups
  let mut pending := todo.toArray
  let mut seen : NameHashSet := todo.foldl (fun s n => s.insert n) {}
  let mut readers : Std.HashMap Name (List Name) := {}
  let mut edges := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    let some ci := kernel.find? n | throw s!"Missing effective kernel declaration {n}"
    for dependency in references ci do
      readers := readers.alter dependency fun previous => some (n :: previous.getD [])
      if !seen.contains dependency then
        seen := seen.insert dependency
        pending := pending.push dependency
      edges := edges + 1
  return ⟨readers, seen.size, edges⟩

/-- Reverse traversal keeps only the requested readers in its result. -/
def readersAmong (graph : Reverse) (readers : NameHashSet) (supplier : Name) : NameHashSet := Id.run do
  let mut pending := #[supplier]
  let mut seen : NameHashSet := ({} : NameHashSet).insert supplier
  let mut found : NameHashSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if readers.contains n then found := found.insert n
    for parent in graph.readers.getD n [] do
      if !seen.contains parent then
        seen := seen.insert parent
        pending := pending.push parent
  return found

end OctoberRecovery.ProofGraph
