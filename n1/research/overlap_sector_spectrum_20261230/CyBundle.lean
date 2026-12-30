import CyIntegral
import CyLinear
import GsEnd

/-!
# Central coordinates and Euclidean chiral moments without a prior decomposition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

theorem integrated : MomentClaim := by
  intro T s a n d u e r
  obtain ⟨X,t,m,o⟩ := spectrum_model s a n
  letI := t
  letI := m
  obtain ⟨c,h,b,S,g,μ,k,i,f,y,v,j,l⟩ := o
  haveI := c
  haveI := h
  haveI := b
  obtain ⟨E,z,B,D,p,q,w,_,_⟩ := ChiralValues.construct s a d u e r
  obtain ⟨φ,J,W,x,coord⟩ := coordinates s a g μ k f E p z q
  exact ⟨X,t,m,c,h,b,S,g,μ,k,i,f,y,v,j,l,cyclic s a g μ k f,
    E,z,B,D,φ,J,W,p,q,w,x,coord,linear_values s g k i x,
    equations s a d u e r p q w coord⟩

#print axioms CyclicSpectrum.integrated
end CyclicSpectrum
