import LiTarget
import LiDiagonal
import LiComplete
import LiCalculus
import LiAdditive
import LiSplit
import LiDensity

/-!
# The full diagonal algebra and its projection-valued measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem supplied : Supplied := by
  intro T s a X t c y m x S g μ b i r U j
  have o := diagonal s a g μ b r U j
  obtain ⟨P,p⟩ := family o
  exact ⟨o,complete s a g μ b r o,positive s g μ b r o,calculus s g μ b i r o,
    topology s g μ b r o,⟨P,p,boolean s g μ b r P p,additive s g μ b r P p⟩,
    density s g μ b r o⟩

theorem construct : Target := by
  intro w T s a X t c y m x S g μ b i r
  obtain ⟨U,j,_⟩ := w s a g μ b r
  exact supplied s a g μ b i r U j

theorem from_model : ModelClaim := by
  intro w T s a X t m l
  obtain ⟨c,y,x,S,g,μ,b,i,r,j,p,d,h⟩ := l
  have e := construct w s a g μ b i r
  exact ⟨c,y,x,S,g,μ,b,i,r,j,p,d,h,w s a g μ b r,e,e.2.2.2.2.2.2.mp d⟩

#print axioms SectorLInfinity.supplied
#print axioms SectorLInfinity.construct
#print axioms SectorLInfinity.from_model
end SectorLInfinity
