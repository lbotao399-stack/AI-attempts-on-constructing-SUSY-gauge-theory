import GnGram
import GnComplete

/-!
# The canonical map kills exactly the null space, a left ideal
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

variable {φ : localPoly T →ₗ[ℂ] ℂ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : localPoly T →ₗ[ℂ] H}

theorem matrix (s : Seed T)
    (r : ∀ A B, ⟪q A,q B⟫_ℂ = ker s φ A B)
    {A D B Y : localPoly T} (h : Adj T A D) (e : Y.val = D.val * B.val) :
    ⟪q A,q B⟫_ℂ = φ Y := by
  have d : D.val = (rev s A).val :=
    IsAdj.unique (T := T) (X := A.val) (Y := D.val) h (rev_adj s A)
  rw [r]
  exact congrArg φ (Subtype.ext ((congrArg (· * B.val) d.symm).trans e.symm))

theorem null_left (s : Seed T)
    (r : ∀ A B, ⟪q A,q B⟫_ℂ = ker s φ A B) (A B : localPoly T)
    (i : q B = 0) : q (times A B) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [r,left_identity s (D := rev s A) (A := A) (rev_adj s A),← r,i,inner_zero_right]

theorem inner_act (s : Seed T)
    (r : ∀ A B, ⟪q A,q B⟫_ℂ = ker s φ A B)
    {π : localPoly T →ₗ[ℂ] Module.End ℂ (LinearMap.range q)}
    (u : ∀ A B, π A (q.rangeRestrict B) = q.rangeRestrict (times A B))
    {A D : localPoly T} (j : Adj T A D) (v w : LinearMap.range q) :
    ⟪(w : H),(π A v : H)⟫_ℂ = ⟪(π D w : H),(v : H)⟫_ℂ := by
  obtain ⟨B,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q)) v
  obtain ⟨C,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q)) w
  rw [u,u]
  change ⟪q C,q (times A B)⟫_ℂ = ⟪q (times D C),q B⟫_ℂ
  rw [r,r,left_identity s j]

#print axioms SectorGNS.matrix
#print axioms SectorGNS.null_left
#print axioms SectorGNS.inner_act
end SectorGNS
