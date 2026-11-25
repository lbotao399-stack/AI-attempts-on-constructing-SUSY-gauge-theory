-- SPDX-License-Identifier: Apache-2.0
import Lean

open Lean

namespace OctoberRecovery.ObjectComparison

deriving instance BEq for QuotKind
deriving instance BEq for QuotVal
deriving instance BEq for InductiveVal
deriving instance BEq for ConstantInfo

def sameConstant (a b : ConstantInfo) : Bool := Id.run do
  unless a == b && a.type.equal b.type do return false
  match a.value? true, b.value? true with
  | some x, some y => unless x.equal y do return false
  | none, none => pure ()
  | _, _ => return false
  if let .recInfo x := a then
    let .recInfo y := b | return false
    for (l, r) in x.rules.zip y.rules do
      unless l.rhs.equal r.rhs do return false
  return true

end OctoberRecovery.ObjectComparison
