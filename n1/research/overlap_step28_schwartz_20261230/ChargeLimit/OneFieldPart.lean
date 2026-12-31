import ChargeLimit.ConeIff

/-! Restrict a translation representation to the closure of an invariant subspace. The subspace itself need not be closed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.OneField
open Spectral
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D E : Submodule ℂ H} {R : Spectral.Rep H} {C : R.Core D}

abbrev withinCore (E : Submodule ℂ H) := E.comap E.topologicalClosure.subtype

lemma within_dense (E : Submodule ℂ H) :
    Dense (withinCore E : Set E.topologicalClosure) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨u,hu,hh⟩ := Metric.mem_closure_iff.mp
    (show (x:H) ∈ closure (E : Set H) from x.property) ε hε
  exact ⟨⟨u,E.le_topologicalClosure hu⟩,hu,hh⟩

def Stable (R : Spectral.Rep H) (E : Submodule ℂ H) :=
  ∀ x : X, ∀ u ∈ E, R.U x u ∈ E

lemma Stable.closure (h : Stable R E) : Stable R E.topologicalClosure := by
  intro x
  exact closure_minimal (s:=(E : Set H)) (t:=(R.U x) ⁻¹' (E.topologicalClosure : Set H))
    (fun u hu => E.le_topologicalClosure (h x u hu))
    (E.isClosed_topologicalClosure.preimage (R.U x).continuous)

def Stable.move (h : Stable R E) (x : X) : E →ₗᵢ[ℂ] E where
  toFun u := ⟨R.U x u,h x u u.property⟩
  map_add' u v := Subtype.ext (map_add (R.U x) u.val v.val)
  map_smul' z v := Subtype.ext (map_smul (R.U x) z v.val)
  norm_map' v := (R.U x).norm_map v

lemma Stable.onto (h : Stable R E) (x : X) : Function.Surjective (h.move x) := by
  intro v
  refine ⟨h.move (-x) v,Subtype.ext ?_⟩
  change R.U x (R.U (-x) v) = v.val
  rw [← R.add,add_neg_cancel,R.zero]

def Stable.restrict (h : Stable R E) : Spectral.Rep E where
  U x := LinearIsometryEquiv.ofSurjective (h.move x) (h.onto x)
  zero v := Subtype.ext (R.zero v)
  add x y v := Subtype.ext (R.add x y v)
  cont v := (R.cont v).subtype_mk _

lemma Stable.restrict_apply (h : Stable R E) (x : X) (v : E) :
    (h.restrict.U x v:H) = R.U x v := rfl

end ChargeLimit.OneField
