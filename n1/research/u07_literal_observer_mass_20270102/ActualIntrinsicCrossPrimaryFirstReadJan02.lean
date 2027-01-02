import ActualIntrinsicTraceEncodeJan02

/-! Cross-primary first source normalization with the original
accepted static first inverse. This receiver does not identify
the global numbered roles: each side uses its own actual role
decoder, then compares the original intrinsic physical role.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.IntrinsicStageJan02
open Step17Source.Occupied.Marked
variable {Seed K Ticket Exp Basis Mark Read : Type}
  [DecidableEq Seed] [DecidableEq K] [DecidableEq Ticket] [DecidableEq Exp]
  [DecidableEq Basis] [DecidableEq Mark]
local notation "Key"=>Finset Seed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (k:Key)

/-- The accepted original static field gives the exact normalized
first record, not just its basis cardinality. A physical zero
basis with a first record remains some (empty basis, I). -/
theorem actualStaticFirstCrossPrimaryEqJan02
    (a b:List (Option (Key×Finset Basis×Finset Mark)))
    (u:Option (Finset Basis×Finset Mark))
    (ha:actualStaticFirstEncode k a=some u)
    (hb:actualStaticFirstEncode k b=some u):a=b:=by
  rw [actualStaticFirstEncodeExact k a u ha,
      actualStaticFirstEncodeExact k b u hb]

/-- Different actual source role types can be decoded by their
own physical key map. Once the actual original prior decoder
factors through that physical key, equal normalized first data
imply identical ordered physical reads. This is a concrete
congruence receiver for the literal prior source, not a claim
that arbitrary priorRead callbacks satisfy this factorization. -/
theorem actualStaticFirstCrossPrimaryReadJan02
    {A B:Type}
    (a:List (A×Finset Basis×Finset Mark))
    (b:List (B×Finset Basis×Finset Mark))
    (ea:A→Key)(eb:B→Key)
    (ra:A→Finset Mark→Finset Basis→List Read)
    (rb:B→Finset Mark→Finset Basis→List Read)
    (r0:Key→Finset Mark→Finset Basis→List Read)
    (u:Option (Finset Basis×Finset Mark))
    (ha:actualStaticFirstEncode k
      (a.map (fun t=>some (ea t.1,t.2.1,t.2.2)))=some u)
    (hb:actualStaticFirstEncode k
      (b.map (fun t=>some (eb t.1,t.2.1,t.2.2)))=some u)
    (hra:∀t∈a,ra t.1 t.2.2 t.2.1=r0 (ea t.1) t.2.2 t.2.1)
    (hrb:∀t∈b,rb t.1 t.2.2 t.2.1=r0 (eb t.1) t.2.2 t.2.1):
    a.flatMap (fun t=>ra t.1 t.2.2 t.2.1)=
      b.flatMap (fun t=>rb t.1 t.2.2 t.2.1):=by
  have h:=actualStaticFirstCrossPrimaryEqJan02 k _ _ u ha hb
  let r:Option (Key×Finset Basis×Finset Mark)→List Read:=fun t=>
    match t with | none=>[] | some t=>r0 t.1 t.2.2 t.2.1
  have hA:a.flatMap (fun t=>ra t.1 t.2.2 t.2.1)=
      (a.map (fun t=>some (ea t.1,t.2.1,t.2.2))).flatMap r:=by
    rw [List.flatMap_map]
    apply List.flatMap_congr_left
    intro t ht
    exact hra t ht
  have hB:b.flatMap (fun t=>rb t.1 t.2.2 t.2.1)=
      (b.map (fun t=>some (eb t.1,t.2.1,t.2.2))).flatMap r:=by
    rw [List.flatMap_map]
    apply List.flatMap_congr_left
    intro t ht
    exact hrb t ht
  rw [hA,hB,h]

/-- The E geometry's basis site list literally erases the natural
first ordinal (and the mark subset) but not the physical basis.
This applies before the original support/rectangle/H600 computation. -/
theorem actualStaticFirstUnderlyingBasisSitesJan02
    {A B Site:Type}
    (a:List (A×Finset Basis×Finset Mark))
    (b:List (B×Finset Basis×Finset Mark))
    (ea:A→Key)(eb:B→Key)(site:Basis→Site)
    (u:Option (Finset Basis×Finset Mark))
    (ha:actualStaticFirstEncode k
      (a.map (fun t=>some (ea t.1,t.2.1,t.2.2)))=some u)
    (hb:actualStaticFirstEncode k
      (b.map (fun t=>some (eb t.1,t.2.1,t.2.2)))=some u):
    a.flatMap (fun t=>t.2.1.toList.map site)=
      b.flatMap (fun t=>t.2.1.toList.map site):=by
  have h:=actualStaticFirstCrossPrimaryEqJan02 k _ _ u ha hb
  let f:Option (Key×Finset Basis×Finset Mark)→List Site:=fun t=>
    match t with | none=>[] | some t=>t.2.1.toList.map site
  have hf:=congrArg (List.flatMap f) h
  simpa [List.flatMap_map,f] using hf

end Step17Source.Occupied.IntrinsicStageJan02
