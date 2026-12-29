import XuGap.ActualNativeRepairOwnerPathWinding948
import XuGap.ActualStationaryPhysicalSignedWind944

/-! Original U02 siteFlags vertices of each bad positive physical
plaquette, carried by originalSite. With the actual mark join relation
every bad face contributing to a connected component has its base in
that same component. No repeated mark is charged as a new face. -/
namespace XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairMarkRadius948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualStationaryPhysicalSignedWind944
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualFiniteSU2OverlapU01 (advance)
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]
noncomputable section

-- Literal original ActualU2Flags.Face and ActualU2SiteFlags.faceSites,
-- expressed via the verified originalSite physical coordinate map.
abbrev FlagFace (n:ℕ):=PSite n × {p:Fin 4×Fin 4 // p.1<p.2}

def flagVertices (p:FlagFace n):Finset (Site n):=
  {originalSite p.1,originalSite (advance p.1 p.2.val.1),
    originalSite (advance p.1 p.2.val.2),
    originalSite (advance (advance p.1 p.2.val.1) p.2.val.2)}

def marks (F:Finset (FlagFace n)):Finset (Site n):=F.biUnion flagVertices

def ownerFaces (F:Finset (FlagFace n))(C:Finset (Site n)):Finset (FlagFace n):=
  F.filter fun p=>originalSite p.1∈C

theorem flag_vertex_card (p:FlagFace n):(flagVertices p).card≤4:=by
  classical
  unfold flagVertices
  exact Finset.card_le_four

theorem flag_base_lift (p:FlagFace n)(y:Site n)(hy:y∈flagVertices p):
    ∃ r:Index,torusShift n (originalSite p.1) r=y ∧ ∀ i,|r i|≤(2:ℤ):=by
  classical
  simp only [flagVertices,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with h|h|h|h
  · exact ⟨0,by rw [torusShift_zero,h],fun i=>by simp⟩
  · refine ⟨Pi.single p.2.val.1 (1:ℤ),by rw [h,originalSite_advance_step],?_⟩
    intro i; by_cases hi:i=p.2.val.1 <;> simp [Pi.single_apply,hi]
  · refine ⟨Pi.single p.2.val.2 (1:ℤ),by rw [h,originalSite_advance_step],?_⟩
    intro i; by_cases hi:i=p.2.val.2 <;> simp [Pi.single_apply,hi]
  · refine ⟨Pi.single p.2.val.1 (1:ℤ)+Pi.single p.2.val.2 (1:ℤ),?_,?_⟩
    · rw [h,originalSite_advance_step,originalSite_advance_step,torusShift_add]
    · intro i
      change |(Pi.single p.2.val.1 (1:ℤ) : Index) i + (Pi.single p.2.val.2 (1:ℤ) : Index) i|≤(2:ℤ)
      by_cases h1:i=p.2.val.1 <;> by_cases h2:i=p.2.val.2 <;>
        simp [Pi.single_apply,h1,h2,ne_of_lt p.2.property,ne_of_gt p.2.property]

theorem flag_base_join (b:ℕ)(hb:1≤b)(F:Finset (FlagFace n))(p:FlagFace n)(hp:p∈F)
    (y:Site n)(hy:y∈flagVertices p):markJoin b (marks F) (originalSite p.1) y:=by
  classical
  obtain ⟨r,hr,hrb⟩:=flag_base_lift p y hy
  refine ⟨Finset.mem_biUnion.mpr ⟨p,hp,by simp [flagVertices]⟩,
    Finset.mem_biUnion.mpr ⟨p,hp,hy⟩,r,hr,?_⟩
  intro i
  exact (hrb i).trans (by omega)

theorem actual_component_face_cover (b:ℕ)(hb:1≤b)(F:Finset (FlagFace n))
    (C:Finset (Site n))(hC:C⊆marks F)
    (hclosed:∀ x∈C,∀ y,markJoin b (marks F) x y→y∈C):
    C⊆(ownerFaces F C).biUnion flagVertices:=by
  classical
  intro x hx
  obtain ⟨p,hp,hpx⟩:=Finset.mem_biUnion.mp (hC hx)
  have hj:=mark_join_symmetric b (marks F) (flag_base_join b hb F p hp x hpx)
  have hbase:=hclosed x hx (originalSite p.1) hj
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hbase⟩,hpx⟩

theorem actual_component_face_card (b:ℕ)(hb:1≤b)(F:Finset (FlagFace n))
    (C:Finset (Site n))(hC:C⊆marks F)
    (hclosed:∀ x∈C,∀ y,markJoin b (marks F) x y→y∈C):
    C.card≤(ownerFaces F C).card*4:=by
  classical
  exact (Finset.card_le_card (actual_component_face_cover b hb F C hC hclosed)).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun p _=>flag_vertex_card p))

theorem actual_winding_face_count (b:ℕ)(hb:1≤b)(F:Finset (FlagFace n))
    (C:Finset (Site n))(hC:C⊆marks F)
    (hclosed:∀ x∈C,∀ y,markJoin b (marks F) x y→y∈C)
    (hc:∀ x∈C,∀ y∈C,Relation.ReflTransGen (markJoin b C) x y)
    (x:Site n)(hx:x∈C)(u:OwnerSite b C)(l:List Index)(p:OwnerPath b C u u l)
    (hn:l.sum≠0):
    (n:ℤ)≤16*(b:ℤ)*((ownerFaces F C).card:ℤ)+1:=by
  have h1:=actual_winding_mark_price b C hc x hx u l p hn
  have h2: (C.card:ℤ)≤(ownerFaces F C).card*4:=by
    exact_mod_cast actual_component_face_card b hb F C hC hclosed
  have h3:0≤(b:ℤ):=by positivity
  nlinarith

theorem distinct_component_face_rosters (F:Finset (FlagFace n))(C D:Finset (Site n))
    (h:Disjoint C D):Disjoint (ownerFaces F C) (ownerFaces F D):=by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Finset.disjoint_left.mp h (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

end
end XuGap.ActualNativeRepairBadFacePrice948

#print axioms XuGap.ActualNativeRepairBadFacePrice948.flag_vertex_card
#print axioms XuGap.ActualNativeRepairBadFacePrice948.flag_base_lift
#print axioms XuGap.ActualNativeRepairBadFacePrice948.actual_component_face_cover
#print axioms XuGap.ActualNativeRepairBadFacePrice948.actual_component_face_card
#print axioms XuGap.ActualNativeRepairBadFacePrice948.actual_winding_face_count
#print axioms XuGap.ActualNativeRepairBadFacePrice948.distinct_component_face_rosters
