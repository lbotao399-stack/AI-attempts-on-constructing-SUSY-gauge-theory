import B7ActualOldGammaFullOwnerRoster432
import Mathlib.Logic.Relation

/-! Exact overlap-component contraction for a complete
physical ratio block. Duplicate selected scalar role keys
with SAME nonempty projected physical support are a clique;
one proof-only block key recovers precisely the same
connected physical groups. The map is defined on the
actual finite SELECTED occurrence roster only. No graph
modification by a post-hoc enlargement of support.
Source-only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {U V X:Type}[DecidableEq X]

def actualOldPhysicalOverlapStep432(s:U→Finset X)(a b:U):Prop:=
  ∃x,x∈s a∧x∈s b

def actualOldPhysicalOverlapReach432(s:U→Finset X)(a b:U):Prop:=
  Relation.ReflTransGen (actualOldPhysicalOverlapStep432 s) a b

variable (π:U→V)(s:U→Finset X)(t:V→Finset X)
variable (hS:∀u,s u=t(π u))(hSurj:Function.Surjective π)

/-- Actual graph edges are physical overlap; an image
self-loop is harmless for reflexive reachability. -/
theorem actualOldPhysicalOverlapReachPush432{a b:U}
    (h:actualOldPhysicalOverlapReach432 s a b):
    actualOldPhysicalOverlapReach432 t (π a) (π b):=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail h hstep ih=>
    obtain ⟨x,hx,hy⟩:=hstep
    rw [hS,hS] at hx hy
    exact ih.tail ⟨x,hx,hy⟩

/-- Every duplicate fiber has nonempty same physical support
(the actual ratio endpoint already gives such a witness).
This is the condition for exact connected components:
a nonempty fiber of empty-support vertices must NOT be
merged merely because all empty supports agree. -/
variable (hNonempty:∀u v:U,π u=π v→u≠v→(t(π u)).Nonempty)

theorem actualOldPhysicalOverlapReachLift432{a b:V}
    (h:actualOldPhysicalOverlapReach432 t a b)
    (u v:U)(hu:π u=a)(hv:π v=b):
    actualOldPhysicalOverlapReach432 s u v:=by
  induction h generalizing u v with
  | refl=>
    by_cases huve:u=v
    · subst v;exact Relation.ReflTransGen.refl
    · obtain ⟨x,hx⟩:=hNonempty u v (hu.trans hv.symm) huve
      exact Relation.ReflTransGen.single ⟨x,by simpa [hS] using hx,
        by simpa [hS,hu,hv] using hx⟩
  | @tail b c h hstep ih=>
    obtain ⟨q,hq⟩:=hSurj b
    have huq:=ih u q hu hq
    obtain ⟨x,hx,hy⟩:=hstep
    exact huq.tail ⟨x,by simpa [hS,hq] using hx,
      by simpa [hS,hv] using hy⟩

theorem actualOldPhysicalOverlapQuotientReachIff432(u v:U):
    actualOldPhysicalOverlapReach432 s u v↔actualOldPhysicalOverlapReach432 t (π u) (π v):=
  ⟨actualOldPhysicalOverlapReachPush432 π s t hS,
    fun hh=>actualOldPhysicalOverlapReachLift432 π s t hS hSurj hNonempty hh u v rfl rfl⟩

/-- Components of the ORIGINAL overlap occurrence graph
have the same physical support union under the quotient.
This is an equality of actual unions, not their sizes
or a neighborhood superset. -/
variable [Fintype U][Fintype V][DecidableEq U][DecidableEq V]

def actualOldPhysicalOverlapComponentSupport432(s:U→Finset X)(u:U):Finset X:=
  (Finset.univ.filter (actualOldPhysicalOverlapReach432 s u)).biUnion s

theorem actualOldPhysicalOverlapQuotientSupportEq432(u:U):
    actualOldPhysicalOverlapComponentSupport432 s u=
      actualOldPhysicalOverlapComponentSupport432 t (π u):=by
  classical
  ext x
  simp only [actualOldPhysicalOverlapComponentSupport432,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,hx⟩
    exact ⟨π a,(actualOldPhysicalOverlapQuotientReachIff432 π s t hS hSurj hNonempty u a).mp ha,
      by simpa [hS] using hx⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨b,hb⟩:=hSurj a
    have hb':actualOldPhysicalOverlapReach432 t (π u) (π b):=by simpa [hb] using ha
    exact ⟨b,(actualOldPhysicalOverlapQuotientReachIff432 π s t hS hSurj hNonempty u b).mpr hb',
      by simpa [hS,hb] using hx⟩

end
end Step17Source.Occupied.Marked
