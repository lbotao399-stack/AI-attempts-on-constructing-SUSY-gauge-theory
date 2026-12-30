import EbTClaim
import EbPBoard
import EbCTerm
import SlbExtend

/-! The two bounded slab operators on the actual Hilbert space are constructed
from the word action. They are never supplied as hypotheses. -/
noncomputable section
open Filter Topology Set
open scoped NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients SlabDensity
namespace SlabTrace
variable {T : Theory} {I : Type}

theorem dense {E : I → T.U.smooth}
    (d : Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H)) :
    DenseRange (q E) := by
  have h : Submodule.span ℂ (Set.range (fun i => (E i : T.H))) ≤ LinearMap.range (q E) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨atom i,q_atom E i⟩
  exact fun v => closure_mono (show (Submodule.span ℂ
    (Set.range (fun i => (E i : T.H))) : Set T.H) ⊆ Set.range (q E) from h) (d v)

theorem action : ActionClaim := by
  intro T I E G d e a R b
  have x := dense d
  obtain ⟨F,k,i⟩ := SlabFields.extension (q E) ((q E).comp a.A) x b.rate
    (SlabFields.estimate (gram e) b.rate b.1 b.growth)
  refine ⟨F,⟨i,k⟩,fun L y => SlabFields.ext x (fun u => ?_)⟩
  exact (y.1 u).trans (i u).symm

#print axioms SlabTrace.dense
#print axioms SlabTrace.action
end SlabTrace
