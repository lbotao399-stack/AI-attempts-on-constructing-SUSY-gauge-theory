import SiSign

/-!
# Combine the spectrum construction with the old-field action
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

theorem sign_model : ModelClaim := by
  intro T M ι V k γ s a u h j e X t m y
  obtain ⟨c,d,b,S,g,μ,f,i,r,n,v,z,q⟩ := y
  exact ⟨c,d,b,S,g,μ,f,i,r,n,v,z,q,signed g μ f i r q s a u h j e⟩

theorem from_spectrum : FromSpectrum := by
  intro w T M ι V k γ s a n u h j e
  obtain ⟨X,t,m,y⟩ := w s a n
  exact ⟨X,t,m,sign_model s a u h j e y⟩

#print axioms SectorSign.sign_model
#print axioms SectorSign.from_spectrum
end SectorSign
