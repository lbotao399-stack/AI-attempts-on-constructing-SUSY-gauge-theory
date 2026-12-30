import EbGWord
import EbGPositive

/-! Reflection quotient to a unique spatial kernel, sharp form and smooth
field using only the positive-time slab family. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues OsReflection
open WordShift SlabTransfer SlabCoefficients SlabTrace
namespace SlabGluing

theorem reflected : ReflectedClaim := by
  intro T B L R M P C S h s k m
  letI := S.normed
  letI := S.inner
  intro U a y
  obtain ⟨E,e,d,z,_,_⟩ := slab_os B M P C S s k m.2 U a y
  have g : Gram E (OsReflection.kernel R h) := by
    intro j i
    rw [e,e,U.inner_map_map,k.2.1]
  have l : Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) := by
    simp only [e]
    exact os_dense S k U
  have x : ∀ t : tangent, ∀ i, T.U.trans t (E i) = (E (P t i) : T.H) := by
    intro t i
    rw [e,e,y]
  exact ⟨E,e,d,fun A => positive B E _ P C A s l z (retreat_words M C m.2) g x
    (fun _ => injective m _) (SlabGluing.mixed m)⟩

#print axioms SlabGluing.reflected
end SlabGluing
