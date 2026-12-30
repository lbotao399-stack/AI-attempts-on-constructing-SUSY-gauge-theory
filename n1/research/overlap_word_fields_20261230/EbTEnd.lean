import EbTDensity
import EbPWidth

/-! Equivalence between the discrete word formula and the genuine spectral
matrix element. In one direction neither a difference mesh nor its limit
has to be supplied. -/
noncomputable section
open Filter Topology Set
open scoped NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients SlabDensity
namespace SlabTrace

theorem identified : IdentifiedClaim := by
  intro T B I C E G d g r k A D n p j
  constructor
  · rintro ⟨a,b,u,v,e⟩
    obtain ⟨F,⟨f,_⟩,_⟩ := action E G d k a _ u
    obtain ⟨L,⟨l,_⟩,_⟩ := action E G d k b _ v
    refine ⟨a,b,step,u,v,step_pos,step_zero,fun w z => ?_⟩
    rw [e F L f l]
    exact density_limit B C E G g r k a b F L f l _ (width_pos n) step step_pos step_zero _ _ _
  · rintro ⟨a,b,h,u,v,t,z,e⟩
    refine ⟨a,b,u,v,fun F L f l w i => ?_⟩
    exact tendsto_nhds_unique (e w i)
      (density_limit B C E G g r k a b F L f l _ (width_pos n) h t z _ _ _)

#print axioms SlabTrace.identified
end SlabTrace
