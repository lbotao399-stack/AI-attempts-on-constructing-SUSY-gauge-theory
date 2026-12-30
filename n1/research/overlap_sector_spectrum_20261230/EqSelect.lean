import EqPowers
import CyBundle
import SiEnd
import LoScalarEnd
import PvEnd

/-!
# The same measure and functions carry the reconstruction and the sign action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open SectorSign SectorSymmetry CyclicSpectrum
namespace SignedMoments
variable {T : Theory}

theorem selection : SelectionClaim := by
  intro T M ι V k γ s a n old tot inv d u b r
  obtain ⟨X,t,m,c,h,o,S,g,μ,alg,i,w,y,v,dom,l,G,E,z,ρ,σ,action,p,q,f,ind,cov,read,sg⟩ :=
    SectorSign.from_spectrum SectorSpectrum.spectrum_model s a n old tot inv b
  haveI := w.2.1
  obtain ⟨U,real,_⟩ := cyclic s a g μ alg w
  obtain ⟨⟨B⟩,k'⟩ := ChiralValues.symbols s d
  obtain ⟨D,j,_⟩ := k' B
  have lift : CyclicSpectrum.Implements T g z (fun A => ρ A) := by
    intro A
    refine ⟨g.symm (ρ A),f A,?_,?_⟩
    · have e := i.norm_map_of_map_zero (map_zero g) (g.symm (ρ A))
      rw [g.apply_symm_apply] at e
      exact e.symm.trans (read_values g μ alg i w s a E p z q ρ f A).1
    · intro x
      rw [g.apply_symm_apply]
  have coord := CyclicSpectrum.setup s alg real lift
  have e : Equations T μ D (fun V => ρ V) (fun A => U (flag μ A)) :=
    equations s a d u b r p q j coord
  exact ⟨X,t,m,c,h,o,S,g,μ,alg,i,w,y,v,dom,l,G,E,z,ρ,σ,U,B,D,_,_,
    action,p,q,f,ind,cov,real,j,sg,coord,e,(read _).2.2.2,powers sg e⟩

#print axioms SignedMoments.selection
end SignedMoments
