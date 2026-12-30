import BcrClaim
import SdTransfer
import SdBounded
import SdSigned
import GnGlobalEnd
import LiEnd
import AtEnd
import SpcEnd
import CyEnd
import UvPEnd

/-!
# Recover the standard probability model from the physical separability hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open StandardSpectrum SectorLInfinity CyclicSpectrum TopologicalSpace
namespace BorelCoordinates
variable {T : Theory}

theorem standard : CompactToBorel := by
  intro T s a e fin ex X t c y m x S g μ h i r
  obtain ⟨U,u,_⟩ := CyclicSpectrum.cyclic s a g μ h r
  letI := SectorSeparable.hilbert s e fin ex
  have sep : SeparableSpace (Lp ℂ 2 μ) := U.isometry.isEmbedding.separableSpace
  obtain ⟨π,ν,p,w,k,l,o,d⟩ := resolution μ r.1 r.2.1 sep
  have q := supplied s a g μ h i r U u
  obtain ⟨z,⟨b,rho⟩,_⟩ := transfer g μ ν π d r U u
  obtain ⟨W,w',_⟩ := d.2.2
  obtain ⟨J,j,_⟩ := q.2.2.2.1
  exact ⟨q,π,ν,p,w,k,l,o,d,z,_,b,rho W w',bounded g μ ν π d z b J (fun f => (j.1 f).1)⟩

#print axioms BorelCoordinates.standard
end BorelCoordinates
