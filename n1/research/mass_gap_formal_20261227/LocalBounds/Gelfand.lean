import LocalBounds.Diagonal
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Spectral coordinates for a commuting family of bounded operators

The scalar characters are continuous on the generated norm-closed
star algebra. Each fixed evaluation is measurable on the representation
space. No countability is required of the set of operators.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

open WeakDual
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Compose.closedStar (S : Set (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ S).topologicalClosure

theorem Compose.closed_star_contains (S : Set (H →L[ℂ] H)) : S ⊆ closedStar S :=
  fun _ h => StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S h)

theorem Compose.closed_star_closed (S : Set (H →L[ℂ] H)) :
    IsClosed (closedStar S : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem Compose.closed_star_comm (S : Set (H →L[ℂ] H))
    (h : ∀ a ∈ S, ∀ b ∈ S, a*b = b*a)
    (hstar : ∀ a ∈ S, star a ∈ S) : ∀ a b : closedStar S, a*b = b*a := by
  let r := StarAlgebra.adjoinCommRingOfComm ℂ h (fun a ha b hb => h a ha _ (hstar b hb))
  exact (StarSubalgebra.commRingTopologicalClosure (StarAlgebra.adjoin ℂ S) r.mul_comm).mul_comm

theorem Compose.gelfand_diagonal (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (closed : IsClosed (A : Set (H →L[ℂ] H))) (comm : ∀ a b : A, a*b = b*a) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (η : Measure X)
      (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 η) (χ : X → (A →⋆ₐ[ℂ] ℂ)),
      (∀ x, Continuous (χ x)) ∧ (∀ a, Measurable (fun x => χ x a)) ∧
      (∀ (a : A) v, ∀ᵐ x ∂η, W (a.val v) x = χ x a * W v x) := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : CompleteSpace A := closed.completeSpace_coe
  letI : CommCStarAlgebra A := { mul_comm := comm }
  let X := ↥(characterSpace ℂ A)
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let G : A ≃⋆ₐ[ℂ] C(X,ℂ) := gelfandStarTransform A
  let ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := A.subtype.comp (G.symm : C(X,ℂ) →⋆ₐ[ℂ] A)
  obtain ⟨s,η,W,act⟩ := diagonal_representation ρ
  let χ : s × X → (A →⋆ₐ[ℂ] ℂ) := fun z =>
    (ContinuousMap.evalStarAlgHom ℂ ℂ z.2).comp (G : A →⋆ₐ[ℂ] C(X,ℂ))
  refine ⟨s × X,inferInstance,η,W,χ,?_,?_,?_⟩
  · intro z
    exact (z.2.val : A →L[ℂ] ℂ).continuous
  · intro a
    exact (G a).continuous.measurable.comp measurable_snd
  · intro a v
    have e : ρ (G a) = a.val := by
      change A.subtype (G.symm (G a)) = _
      rw [G.symm_apply_apply]
      rfl
    have h := act (G a) v
    rw [e] at h
    exact h

#print axioms XuGap.Compose.closed_star_contains
#print axioms XuGap.Compose.closed_star_closed
#print axioms XuGap.Compose.closed_star_comm
#print axioms XuGap.Compose.gelfand_diagonal
end XuGap
