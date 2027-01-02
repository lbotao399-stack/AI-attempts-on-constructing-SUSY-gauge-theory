import ActualExplicitPriorEmissionShapeJan02

/-!
Original geometry-refined additive emitter labels. Actual q's complete
support, actual anchor and assigned flag set are the immutable fields
from the preceding connected/restore and fitted output records.
A label cannot group distinct physical supports. This is for the fresh
actual emitter before fitting, not a quotient of previous numerical
coefficients. Source candidate; no native replay.
-/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {Site Q E K Mark Read:Type*} [DecidableEq Site]
  [DecidableEq E][DecidableEq K]

structure ActualIntrinsicRegularEmissionJan02 (Site E:Type*) where
  tag:E
  X:Finset Site
  anchor:Site
  deriving DecidableEq

structure ActualIntrinsicFlaggedEmissionJan02 (Site K:Type*) where
  tag:K
  X:Finset Site
  D:Finset Site
  anchor:Site
  deriving DecidableEq

/-- The metadata is the direct actual complete Epre/Kpre and reset
record, with its original support (not the appended final-test halo). -/
structure ActualIntrinsicEmissionGeometryJan02
    (S:ActualExplicitPriorEmissionShapeJan02 Q E K Mark Read) where
  X:Q→Finset Site
  D:Q→Finset Site
  anchor:Q→Site
  root_mem:∀q∈S.keys,anchor q∈X q
  flag_subset:∀q∈S.keys,D q⊆X q
  regular_empty:∀q∈S.keys,∀e,S.emission q=.inl e→D q=∅
  flagged_nonempty:∀q∈S.keys,∀k,S.emission q=.inr k→(D q).Nonempty

variable (S:ActualExplicitPriorEmissionShapeJan02 Q E K Mark Read)
variable (G:ActualIntrinsicEmissionGeometryJan02 (Site:=Site) S)

abbrev EGeom:=ActualIntrinsicRegularEmissionJan02 Site E
abbrev KGeom:=ActualIntrinsicFlaggedEmissionJan02 Site K

def actualIntrinsicEmissionJan02(q:Q):EGeom (Site:=Site)(E:=E)⊕KGeom (Site:=Site)(K:=K):=
  match S.emission q with
  | .inl e=>.inl ⟨e,G.X q,G.anchor q⟩
  | .inr k=>.inr ⟨k,G.X q,G.D q,G.anchor q⟩

def actualIntrinsicEmissionShapeJan02:
    ActualExplicitPriorEmissionShapeJan02 Q (EGeom (Site:=Site)(E:=E))
      (KGeom (Site:=Site)(K:=K)) Mark Read where
  keys:=S.keys
  nodup:=S.nodup
  emission:=actualIntrinsicEmissionJan02 S G
  reads:=S.reads

theorem actualIntrinsicRegularGeometryJan02(q:Q)
    (e:EGeom (Site:=Site)(E:=E))
    (h:actualIntrinsicEmissionJan02 S G q=.inl e):
    S.emission q=.inl e.tag∧G.X q=e.X∧G.anchor q=e.anchor:=by
  unfold actualIntrinsicEmissionJan02 at h
  split at h
  next a ha=>
    have he:=Sum.inl.inj h
    cases he
    exact ⟨ha,rfl,rfl⟩
  next=>contradiction

theorem actualIntrinsicFlaggedGeometryJan02(q:Q)
    (k:KGeom (Site:=Site)(K:=K))
    (h:actualIntrinsicEmissionJan02 S G q=.inr k):
    S.emission q=.inr k.tag∧G.X q=k.X∧G.D q=k.D∧G.anchor q=k.anchor:=by
  unfold actualIntrinsicEmissionJan02 at h
  split at h
  next=>contradiction
  next a ha=>
    have hk:=Sum.inr.inj h
    cases hk
    exact ⟨ha,rfl,rfl,rfl⟩

variable [DecidableEq Q]

def actualIntrinsicRegularGroupSupportJan02(e:EGeom (Site:=Site)(E:=E)):Finset Site:=
  ((S.keys.filter (fun q=>decide (actualIntrinsicEmissionJan02 S G q=.inl e))).toFinset).biUnion G.X

theorem actualIntrinsicRegularGroupSupportExactJan02(e:EGeom (Site:=Site)(E:=E))
    (h:∃q∈S.keys,actualIntrinsicEmissionJan02 S G q=.inl e):
    actualIntrinsicRegularGroupSupportJan02 S G e=e.X:=by
  classical
  obtain ⟨q,hq,he⟩:=h
  ext x
  simp only [actualIntrinsicRegularGroupSupportJan02,Finset.mem_biUnion,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨q',⟨_,h'⟩,hx⟩
    have hg:=actualIntrinsicRegularGeometryJan02 S G q' e (of_decide_eq_true h')
    simpa [hg.2.1] using hx
  · intro hx
    have hg:=actualIntrinsicRegularGeometryJan02 S G q e he
    exact ⟨q,⟨hq,decide_eq_true_eq.mpr he⟩,hg.2.1.symm ▸ hx⟩

theorem actualIntrinsicRegularRootMemJan02(e:EGeom (Site:=Site)(E:=E))
    (h:∃q∈S.keys,actualIntrinsicEmissionJan02 S G q=.inl e):
    e.anchor∈e.X:=by
  obtain ⟨q,hq,he⟩:=h
  have hg:=actualIntrinsicRegularGeometryJan02 S G q e he
  simpa [hg.2.1,hg.2.2] using G.root_mem q hq

theorem actualIntrinsicFlaggedDataJan02(k:KGeom (Site:=Site)(K:=K))
    (h:∃q∈S.keys,actualIntrinsicEmissionJan02 S G q=.inr k):
    k.anchor∈k.X∧k.D.Nonempty∧k.D⊆k.X:=by
  obtain ⟨q,hq,hk⟩:=h
  have hg:=actualIntrinsicFlaggedGeometryJan02 S G q k hk
  exact ⟨by simpa [hg.2.1,hg.2.2.2] using G.root_mem q hq,
    by simpa [hg.2.2.1] using G.flagged_nonempty q hq k.tag hg.1,
    by simpa [hg.2.1,hg.2.2.1] using G.flag_subset q hq⟩

/- Actual previous coefficient/price formulas remain the same sum over
q in its literal emitted label. If the original e/k tags already encode
the displayed geometry, this representation is bijective on nonempty
actual labels, proven by projection/tag plus original structural metadata.
Otherwise this geometry refinement must take place before the new fit,
not after an arbitrary grouped support norm was paid.
-/
end
end Step17Source.Occupied.Marked

/- Second source module block: direct actual complete Epre/Kpre
geometries; this source is to be imported AFTER
ActualChronologicalConnectedFullBank432 in the integrated emitter.
The postfit H_j records carry exactly their actual own support and
D when expanded by each true bad-set branch as in the original reset.
Do not append the final predicate halo here. -/
