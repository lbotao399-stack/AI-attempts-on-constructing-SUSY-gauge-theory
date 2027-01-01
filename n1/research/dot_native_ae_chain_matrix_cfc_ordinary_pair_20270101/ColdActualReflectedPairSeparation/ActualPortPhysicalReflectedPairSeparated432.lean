import ActualPortPhysicalReflectedPairRosterExactSplit432
/-! Genuine positive-time site rosters and their reflected partner
rosters are disjoint. Distinctness is paid on the actual periodic
lattice and preserves coincidence exclusions in the physical whole
paired word; no generic separation premise on the auxiliary words. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortPartnerNodeNegative432(N:Side)(i:Axis)(x:Site N)
    (h0:0<((node x) i).val)(hN:((node x) i).val<N.val):
    N.val<((node (YM.CF.Fixed.partnerSite N i x)) i).val:=by
  have hneq:(node x) i≠0:=by
    intro h; rw [h,ZMod.val_zero] at h0;omega
  letI:NeZero ((node x) i):=⟨hneq⟩
  have he:((node (YM.CF.Fixed.partnerSite N i x)) i)= -((node x) i):=by
    rw [YM.CF.Fixed.node_partner]
    simp [Signed.mirror,Signed.act]
  rw [he,ZMod.val_neg_of_ne_zero]
  change N.val<N.val*2-((node x) i).val
  omega

theorem actualPortPhysicalReflectedRosterSiteList432(X:Sheen m B)(U:Skin m B)(i:Axis)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(w:List (Site (CSide m B)×ActualPortFieldLight432)):
    (actualPortPhysicalReflectedLocalRoster432 X U i Z w).map Prod.fst=
      (w.map Prod.fst).map (YM.CF.Fixed.partnerSite (CSide m B) i):=by
  simp [actualPortPhysicalReflectedLocalRoster432,List.map_map,Function.comp_def]

theorem actualPortPhysicalReflectedPairSeparated432(X:Sheen m B)(U:Skin m B)(i:Axis)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w v:List (Site (CSide m B)×ActualPortFieldLight432))
    (hw:(w.map Prod.fst).Nodup)(hv:(v.map Prod.fst).Nodup)
    (hp:∀ x∈w++v,0<((node x.1) i).val∧((node x.1) i).val<(CSide m B).val):
    ((actualPortPhysicalReflectedPairRoster432 X U i d Z w v).map Prod.fst).Nodup:=by
  let N:=CSide m B
  let p:=YM.CF.Fixed.partnerSite N i
  have hf:Function.Injective p:=by
    intro x y h
    have he:=congrArg p h
    simpa [p,YM.CF.Fixed.square_partnerSite] using he
  have hlist:((actualPortPhysicalReflectedPairRoster432 X U i d Z w v).map Prod.fst)=
      (w.map Prod.fst).map p++v.map Prod.fst:=by
    unfold actualPortPhysicalReflectedPairRoster432
    simp only [List.map_map,Function.comp_def,List.map_append]
    rw [←List.map_append]
    change ((actualPortPhysicalReflectedLocalRoster432 X U i Z w ++ actualPortPhysicalDirectLocalRoster432 (actualPortNativeGaugeField432 U) Z v).map Prod.fst)=_
    rw [List.map_append,actualPortPhysicalReflectedRosterSiteList432]
    simp [actualPortPhysicalDirectLocalRoster432,List.map_map,Function.comp_def,p,N]
  rw [hlist]
  apply (hw.map hf).append hv
  rw [List.disjoint_left]
  intro y hyw hyv
  obtain ⟨x,hxw,hxy⟩:=List.mem_map.mp hyw
  obtain ⟨a,ha,he⟩:=List.mem_map.mp hxw
  obtain ⟨b,hb,hb'⟩:=List.mem_map.mp hyv
  have hwa:=hp a (List.mem_append_left _ ha)
  have hvb:=hp b (List.mem_append_right _ hb)
  have hneg:=actualPortPartnerNodeNegative432 N i a.1 hwa.1 hwa.2
  rw [he,show YM.CF.Fixed.partnerSite N i x=y from hxy,←hb'] at hneg
  change (CSide m B).val<((node b.1) i).val at hneg
  omega
end
end Paper
#print axioms Paper.actualPortPartnerNodeNegative432
#print axioms Paper.actualPortPhysicalReflectedRosterSiteList432
#print axioms Paper.actualPortPhysicalReflectedPairSeparated432
