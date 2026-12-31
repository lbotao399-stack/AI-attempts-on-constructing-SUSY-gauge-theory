import Lean
/-!
Compare the merged modules with the two copies they replace.  Not a module of the package.

    lean --run merged/Compare.lean LIST

A line of LIST: module, object of the first copy, object of the second copy, object of the merged file, separated by tabs.
Every declaration of a copy must be in the merged file with the same type, and every definition with the same value. Names that Lean generates
(`_proof_3`, `match_1`, `_simp_2`, equation lemmas) are compared without their numbers, and are not required one by one.
In the second copy three names are read as renamed: see `renamed`.
-/
open Lean

def renamed : List (Name × Name) :=
  [(`LatticeGap.Fields, `LatticeGap.FieldsWithDer), (`LatticeGap.LabelSpaces, `LatticeGap.LabelSpacesWithDim),
   (`LatticeDag.NormFields, `LatticeDag.NormFieldsWithDer)]

def parts (n : Name) : List String := n.components.map fun c => c.toString (escape := false)
def generated (s : String) : Bool :=
  ["_proof_", "_simp_", "match_", "eq_", "_eq_", "_aux_"].any fun p => s.startsWith p && (s.drop p.length).all fun c => c.isDigit || c == '_'
/-- Generated names, and the parsers and macros of private notations, whose names contain the path of the file. -/
def auxiliary (n : Name) : Bool := (isPrivateName n && (parts n).any fun s => s.startsWith "term" || (s.splitOn "macroRules").length > 1) || (parts n).any fun s => generated s || s ∈ ["splitter", "eq_def", "congr_simp", "congr_eq"]

/-- Drop the module in front of a private name, the numbers of generated names, and apply `renamed` if asked. -/
def clean (second : Bool) (n : Name) : Name := Id.run do
  let mut n := (privateToUserName? n).getD n
  if second then
    for (a, b) in renamed do if a.isPrefixOf n then n := n.replacePrefix a b
  (parts n).foldl (fun m s => .str m (if generated s then "generated" else s)) .anonymous

def same (second : Bool) (e f : Expr) : Bool :=
  let r (s : Bool) (e : Expr) := e.replace fun
    | .const n l => some (.const (clean s n) l)
    | .proj n i b => if s && renamed.any (·.1 == n) then some (.proj (clean s n) i (b.replace fun | .const n l => some (.const (clean s n) l) | _ => none)) else none
    | _ => none
  r second e == r false f

def read (f : String) : IO (Array ConstantInfo) := return (← readModuleData f).1.constants

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut count := 0
  let mut other := 0
  for l in (← IO.FS.lines args.head!) do
    let [mod, a, b, c] := l.splitOn "\t" | throw (IO.userError l)
    let mut m : Std.HashMap Name ConstantInfo := {}
    for k in ← read c do m := m.insert (clean false k.name) k
    let mut n := 0
    for (f, second) in [(a, false), (b, true)] do
      for i in ← read f do
        if auxiliary i.name then continue
        n := n + 1
        match m[clean second i.name]? with
        | none => IO.println s!"MISSING {mod} {i.name}"; bad := bad + 1
        | some k =>
          let v := match i, k with  -- the same kind, and for definitions the same value
            | .defnInfo x, .defnInfo y => same second x.value y.value
            | .thmInfo _, .thmInfo _ | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => true
            | .opaqueInfo x, .opaqueInfo y => same second x.value y.value
            | _, _ => false
          if !(same second i.type k.type && i.levelParams == k.levelParams) then
            IO.println s!"DIFFERENT {mod} {i.name}"; bad := bad + 1
          else if !v then IO.println s!"SAME TYPE, OTHER VALUE {mod} {i.name}"; other := other + 1
    IO.println s!"{mod}: {n} declarations"
    count := count + n
  IO.println s!"{count} declarations compared: {bad} missing or with another type, {other} definitions with another value"
  return if bad == 0 then 0 else 1
