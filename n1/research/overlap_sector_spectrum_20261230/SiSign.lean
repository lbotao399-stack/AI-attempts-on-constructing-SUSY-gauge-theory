import SiTarget
import SiRead
import SiMixed
import SiField
import SiTransport
import SiExchange

/-!
# The sign on an arbitrary supplied commutant spectrum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

theorem signed : SignClaim := by
  intro T X t c y w b S g μ a i r l M ι V k γ s d u h j e
  obtain ⟨G,E,z,m,p,q,_⟩ := SectorSymmetry.construct s d u h j e
  obtain ⟨α,β,_,v,o⟩ := charges u
  obtain ⟨ρ,f,_⟩ := fields g a s d E p z q
  obtain ⟨σ,⟨n,x,y,w⟩,_⟩ := transport g μ a l s d α h β G m
  have cv := w E p z q ρ f
  have sg (t : X) : ρ T.φ (σ t) = -ρ T.φ t := by
    rw [cv _ v,o,map_neg,ContinuousMap.neg_apply]
  have ar := read_values g μ a i r s d E p z q ρ f
  have om := odd_moments s h v o G m E p z q
  refine ⟨G,E,z,ρ,σ,m,p,q,f,x,cv,?_,n,MeasurePreserving.symm σ.toMeasurableEquiv n,y,sg,?_,?_,?_⟩
  · intro W
    obtain ⟨_,j',k',u'⟩ := ar W
    exact ⟨fun x => ⟨j' x,k' x⟩,u'⟩
  · intro k t
    exact ((ar _).2.2.2.1 k).trans (om.2.2.1 k t)
  · intro j k t
    exact (mixed s r f _ (corner_value s d p q T.φ) j k).trans (om.2.2.2 j k t)
  · intro m'
    obtain ⟨a',b',c'⟩ := pairs n sg m'
    exact ⟨a',b',c',fun P q' => (realized n sg m' P q').2⟩

#print axioms SectorSign.signed
end SectorSign
