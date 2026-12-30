import Lean
/-! Compiler plugin. `variable` commands are stored without the check that Lean repeats for the whole list each
time. The complete list is checked once, before the next declaration, and an error there stops the declaration.
The resulting declarations are the same. -/
open Lean Elab Command Term Lean.Parser.Term

initialize seen : IO.Ref UInt64 ← IO.mkRef 0

private def typed (b : Syntax) : Bool :=
  match b with
  | `(bracketedBinderF|($_* : $_ $[$_:binderTactic]?)) => true
  | `(bracketedBinderF|{$_* : $_}) => true
  | `(bracketedBinderF|⦃$_* : $_⦄) => true
  | `(bracketedBinderF|[$_ : $_]) => true
  | `(bracketedBinderF|[$t:term]) => !t.raw.isIdent
  | _ => false

@[builtin_command_elab «variable»] def fastVariable : CommandElab
  | `(variable $binders*) => do
    unless binders.all (typed ·.raw) do throwUnsupportedSyntax
    for binder in binders do
      let varUIds ← (← getBracketedBinderIds binder) |>.mapM (withFreshMacroScope ∘ MonadQuotation.addMacroScope)
      modifyScope fun scope => { scope with varDecls := scope.varDecls.push binder, varUIds := scope.varUIds ++ varUIds }
  | _ => throwUnsupportedSyntax

@[builtin_command_elab Lean.Parser.Command.declaration] def checkedDeclaration : CommandElab := fun _ => do
  let s ← getScope
  let h := hash s.varUIds
  if s.varDecls.isEmpty || (← seen.get) == h then throwUnsupportedSyntax
  let old := (← get).messages
  let run (act : CommandElabM Unit) : CommandElabM MessageLog := do
    modify fun st => { st with messages := {} }
    act
    return (← get).messages
  let mut new ← run <| liftTermElabM <| Term.withAutoBoundImplicit <| Term.elabBinders s.varDecls fun xs => do
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| Term.addAutoBoundImplicits xs none
  if new.hasErrors then
    -- A variable whose type contains a local notation for an earlier variable fails here, but it is legal
    -- as long as no declaration uses it. Check the variables one by one, as Lean does.
    new := {}
    let mut n := 0
    for b in s.varDecls, i in [0:s.varDecls.size] do
      let m ← run do
        modifyScope fun t => { t with varDecls := s.varDecls.extract 0 i, varUIds := s.varUIds.extract 0 n }
        try
          runTermElabM fun _ => Term.withSynthesize <| Term.withAutoBoundImplicit <| Term.elabBinders #[b] fun xs => do
            discard <| Term.addAutoBoundImplicits xs none
        finally modifyScope fun t => { t with varDecls := s.varDecls, varUIds := s.varUIds }
      new := new ++ m
      n := n + (← getBracketedBinderIds b).size
  modify fun st => { st with messages := old ++ new }
  if new.hasErrors then return
  seen.set h
  throwUnsupportedSyntax

initialize inside : IO.Ref Bool ← IO.mkRef false

/-- Run a command with the names of the section variables, but with a trivial type. -/
def withStub (act : CommandElabM α) : CommandElabM α := do
  let s ← getScope
  if s.varDecls.isEmpty then return ← act
  let mut names : Array (TSyntax [`ident, ``Lean.Parser.Term.hole]) := #[]
  for b in s.varDecls do
    for n in ← getBracketedBinderIds b do
      if n.isAnonymous || n == `_ then names := names.push (← `(Lean.Parser.Term.hole| _))
      else names := names.push (mkIdent n)
  unless names.size == s.varUIds.size do throwUnsupportedSyntax
  let stub ← `(bracketedBinderF|($names* : Nat))
  modifyScope fun s => { s with varDecls := #[stub] }
  try act finally modifyScope fun t => { t with varDecls := s.varDecls }

/-- The template of a macro: the right side with its names resolved, and holes for the arguments. -/
inductive Tpl
  | hole (i : Nat)
  | ident (raw : Substring.Raw) (val : Name) (pre : List Syntax.Preresolved)
  | atom (val : String)
  | node (kind : SyntaxNodeKind) (args : Array Tpl)
  deriving Inhabited

partial def Tpl.fill (t : Tpl) (args : Array Syntax) (info : SourceInfo) (scp : MacroScope) (ctx : Name) : Syntax :=
  match t with
  | .hole i => args[i]!
  | .ident raw val pre => .ident info raw (addMacroScope ctx val scp) pre
  | .atom v => .atom info v
  | .node k as => .node info k (as.map (·.fill args info scp ctx))

/-- Resolve the names like the quotation `` `(…) `` does. -/
partial def tpl (vars : Array (Name × Nat)) (secs : NameMap Name) : Syntax → CommandElabM Tpl
  | .ident _ raw val pre => do
    if let some (_, i) := vars.find? (·.1 == val) then return .hole i
    let consts ← resolveGlobalName val
    let sv := Term.Quotation.resolveSectionVariable secs val
    let ns ← resolveNamespaceCore (allowEmpty := true) val
    return .ident raw val ((consts ++ sv).map (fun (n, p) => .decl n p) ++ ns.map .namespace ++ pre)
  | .atom _ v => return .atom v
  | .missing => throwUnsupportedSyntax
  | stx@(.node _ k args) => do
    if stx.isAntiquot || stx.isAntiquotSplice || stx.isTokenAntiquot || stx.isAntiquotSuffixSplice then
      throwUnsupportedSyntax
    return .node k (← args.mapM (tpl vars secs))

/-- A local notation without attributes: declare the parser as usual, and register its macro directly instead of
compiling a definition for it. Only the rule for printing the notation is left out. -/
def nativeNotation : CommandElab
  | ref@`($attrKind:attrKind notation $[: $prec?]? $[(name := $name?)]? $[(priority := $prio?)]? $items* => $rhs) => do
    unless isLocalAttrKind attrKind do throwUnsupportedSyntax
    let prio ← liftMacroM <| evalOptPrio prio?
    let parts ← liftMacroM <| items.mapM expandNotationItemIntoSyntaxItem
    let mut vars := #[]
    for item in items, i in [0:items.size] do
      if item.raw.getKind == ``Lean.Parser.Command.identPrec then vars := vars.push (item.raw[0].getId, i)
    let s ← getScope
    let mut secs : NameMap Name := {}
    for id in (← s.varDecls.flatMapM (getBracketedBinderIds ·)), uid in s.varUIds do secs := secs.insert id uid
    let t ← tpl vars secs rhs
    let cat := mkIdentFrom ref `term
    let kind ← withStub <| elabSyntax (← `($attrKind:attrKind
      syntax $[: $prec?]? $[(name := $name?)]? (priority := $(quote prio)) $[$parts]* : $cat))
    let value : Macro := fun stx => do
      unless stx.getKind == kind do Macro.throwUnsupported
      return t.fill stx.getArgs (← MonadRef.mkInfoFromRefPos) (← getCurrMacroScope) (← MonadQuotation.getContext)
    liftCoreM <| macroAttribute.ext.add
      { key := kind, declName := kind ++ `native, value, isBuiltin := true } .local
  | _ => throwUnsupportedSyntax

/-- Notations do not depend on the types of the section variables, only on their names. -/
@[builtin_command_elab Lean.Parser.Command.notation] def fastNotation : CommandElab := fun stx => do
  if ← inside.get then throwUnsupportedSyntax
  let st ← get
  try nativeNotation stx
  catch e =>
    set st
    unless (e matches .internal ..) do throw e
    if (← getScope).varDecls.isEmpty then throwUnsupportedSyntax
    inside.set true
    try withStub (elabCommand stx) finally inside.set false
