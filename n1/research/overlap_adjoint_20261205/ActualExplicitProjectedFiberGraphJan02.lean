import ActualExplicitGlobalComponentSignatureJan02

/-! The actual projected graph uses the intersection of the complete
physical per-key support, not numerical occupancy and not a selected
Wick-only graph. This direct source theorem removes an independent
component/signature check when those exact local support records are
reassembled. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOrdinaryProjectedComponentWindow851
variable {V X Γ:Type} [DecidableEq X]
variable (S:V→Finset X)(owner:V→Γ)
local notation "G"=>XuGap.mixedPackingGraph944 S

/-- Actual no-cross-edge certificate: the complete physical
supports of different proposed fibers are disjoint. -/
theorem actualPhysicalFiberWalkSameJan02
    (hsep:∀i j,owner i≠owner j→Disjoint (S i) (S j))
    {i j:V}(w:G.Walk i j):owner i=owner j:=by
  induction w with
  | nil=>rfl
  | @cons a b c h p ih=>
    have hab:owner a=owner b:=by
      by_contra hn
      exact h.2 (hsep a b hn)
    exact hab.trans ih

/-- Internal connectivity must be from each ORIGINAL local
physical complete support graph (not from a reconstructed
numeric nonzero term). Once preserved, reachability is exactly
the original partition, with no cross-completion multiplicity. -/
theorem actualPhysicalFiberReachableIffJan02
    (hsep:∀i j,owner i≠owner j→Disjoint (S i) (S j))
    (hconn:∀i j,owner i=owner j→G.Reachable i j)(i j:V):
    G.Reachable i j↔owner i=owner j:=by
  constructor
  · rintro ⟨w⟩
    exact actualPhysicalFiberWalkSameJan02 S owner hsep w
  · exact hconn i j

/-- Actual local connectivity on the restricted complete support
graph lifts through the original member-key inclusion, not an
assumption of global reachability. -/
theorem actualPhysicalFiberRestrictedReachableJan02
    (c:Γ)(i j:{v:V//owner v=c})
    (h:(XuGap.mixedPackingGraph944 (fun v:{v:V//owner v=c}=>S v.val)).Reachable i j):
    G.Reachable i.val j.val:=by
  let f:(XuGap.mixedPackingGraph944 (fun v:{v:V//owner v=c}=>S v.val))→g G:=
    ⟨Subtype.val,fun _ _ h=>⟨fun he=>h.1 (Subtype.ext he),h.2⟩⟩
  rcases h with ⟨w⟩
  exact ⟨w.map f⟩

theorem actualPhysicalFiberExactJan02
    (hsep:∀i j,owner i≠owner j→Disjoint (S i) (S j))
    (hconn:∀c (i j:{v:V//owner v=c}),
      (XuGap.mixedPackingGraph944 (fun v:{v:V//owner v=c}=>S v.val)).Reachable i j)
    (i j:V):G.Reachable i j↔owner i=owner j:=by
  apply actualPhysicalFiberReachableIffJan02 S owner hsep
  intro a b hab
  exact actualPhysicalFiberRestrictedReachableJan02 S owner (owner a)
    ⟨a,rfl⟩ ⟨b,hab.symm⟩ (hconn (owner a) ⟨a,rfl⟩ ⟨b,hab.symm⟩)

/-- Restrict a genuine original support-graph walk to a closed
component predicate. Every intermediate vertex stays in that
component by adjacency closure, so no outside-completion vertex
is introduced in the local graph. -/
theorem actualPhysicalClosedRestrictedWalkJan02(P:V→Prop)
    (hclosed:∀a b,G.Adj a b→P a→P b)
    {a b:V}(w:G.Walk a b)(ha:P a):
    ∃hb:P b,Nonempty ((XuGap.mixedPackingGraph944 (fun v:{v:V//P v}=>S v.val)).Walk
      ⟨a,ha⟩ ⟨b,hb⟩):=by
  induction w with
  | nil=>exact ⟨ha,⟨.nil⟩⟩
  | @cons a b c h w ih=>
    have hb:=hclosed a b h ha
    obtain ⟨hc,⟨v⟩⟩:=ih hb
    exact ⟨hc,⟨.cons ⟨fun he=>h.1 (congrArg Subtype.val he),h.2⟩ v⟩⟩

theorem actualPhysicalClosedRestrictedReachableJan02(P:V→Prop)
    (hclosed:∀a b,G.Adj a b→P a→P b)
    (a b:{v:V//P v})(h:G.Reachable a.val b.val):
    (XuGap.mixedPackingGraph944 (fun v:{v:V//P v}=>S v.val)).Reachable a b:=by
  obtain ⟨w⟩:=h
  obtain ⟨hb,v⟩:=actualPhysicalClosedRestrictedWalkJan02 S P hclosed w a.property
  exact v

/-- The projected support adapter is the actual donor. Thus
the theorem uses every raw, held, window, deleted raw letter,
output-site and owner-support token already present in the
literal completed native decoration. -/
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (D:V→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Q"=>fun k=>actualOldOrdinaryProjectedGraphAdapter432 cutN (D k)
local notation "proj"=>fun k=>projectedDecoratedSupport N M L cutN (Q k)

theorem actualProjectedPhysicalFiberReachableIffJan02
    (hsep:∀i j,owner i≠owner j→Disjoint (proj i) (proj j))
    (hconn:∀c (i j:{v:V//owner v=c}),
      (XuGap.mixedPackingGraph944 (fun v:{v:V//owner v=c}=>proj v.val)).Reachable i j)
    (i j:V):
    (actualProjectedDecoratedComponents N M L cutN Q).Reachable i j↔owner i=owner j:=
  actualPhysicalFiberExactJan02 proj owner hsep hconn i j

end Step17Source.Occupied.Marked
