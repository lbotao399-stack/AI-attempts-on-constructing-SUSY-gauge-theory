import Su2Construction.ThermodynamicStatement
import Su2Construction.Thermal
import Su2Spatial.Proof

/-! The single-measure construction through both volume limits at
fixed positive mass in the stated interval. -/

noncomputable section
open MeasureTheory Filter Topology

namespace XuGap.Su2Construction
open Thermal.Su2Construction

theorem proveInfiniteVolume : InfiniteVolumeLaw where
  marginals := proveMarginalLaw
  spatialTests := proveSpatialTestLaw
  cellTests := proveCellTestLaw
  closure := proveQuasilocalLaw
  arbitrary := by
    intro r ht hs β m hβ hm hu
    obtain ⟨φ,hφ,h⟩ := common_subsequence r ht hs β m hβ hm hu
    exact ⟨φ,hφ,proveSpatialLimitLaw h hm hu (fun i j => ht _ _) (hs.comp hφ.tendsto_atTop)⟩
  thermal := by
    intro s m hm hu
    obtain ⟨u,v,hu',hv,hg⟩ := two_extractions s hm hu
    exact ⟨u,v,hu',hv,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,hg.1,
      fun t => proveSpatialLimitLaw (hg.1.words t) hm hu (hg.1.time t) (hg.1.inner t),
      proveThermalLimitLaw hg.2 hg.1 hm hu⟩

theorem thermodynamic_construction : ThermodynamicConstruction :=
  ⟨thermal_construction,proveInfiniteVolume⟩

#print axioms thermodynamic_construction

end XuGap.Su2Construction
end
