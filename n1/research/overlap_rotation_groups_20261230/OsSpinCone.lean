import OsSpinFrame
import OsSpinClaim

/-!
# Spin rotations preserve the positive cone domains including all component sums
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {h : List L → ℂ} (k : SpinWords M h)

theorem turns_cone {c : ℝ} {x : E4} (A : rotations) (p : conePoint c x) :
    conePoint c (lorentz A.val x) := by
  unfold conePoint
  rw [turns_length,turn_coordinate]
  exact p

theorem rotated_support {c : ℝ} (A : rotations) (w : Word R) (q : InCone c w)
    (y : Word R) (p : y ∈ (k.rotate A (atom w)).support) : InCone c y := by
  intro a m x e
  obtain ⟨b,o,z,zp,rfl⟩ := k.support A w y p a m x e
  exact turns_cone A (q b o z zp)

theorem sum_inside (S : Space (Word R)) (c : ℝ) (u : Word R →₀ ℂ)
    (p : ∀ y ∈ u.support, InCone c y) : S.read u ∈ coneSpace S c := by
  letI := S.normed
  letI := S.inner
  have e : u.sum (fun w a => a • atom w) = u := by
    simp only [atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single u
  rw [← e,Finsupp.sum,map_sum]
  refine (coneSpace S c).sum_mem ?_
  intro w m
  rw [map_smul]
  exact (coneSpace S c).smul_mem _ (Submodule.subset_span ⟨w,p w m,rfl⟩)

theorem spin_cone (S : Space (Word R)) :
    letI := S.normed
    letI := S.inner
    ∀ W : rotations →* (S.H ≃ₗᵢ[ℂ] S.H),
    (∀ A v, W A (S.read v) = S.read (k.rotate A v)) →
    ∀ A c, ∀ v ∈ coneSpace S c, W A v ∈ coneSpace S c := by
  letI := S.normed
  letI := S.inner
  intro W j A c v p
  unfold coneSpace at p
  induction p using Submodule.span_induction with
  | mem v a =>
    obtain ⟨w,q,rfl⟩ := a
    rw [vector,j]
    exact sum_inside S c _ (rotated_support k A w q)
  | zero => rw [map_zero];exact (coneSpace S c).zero_mem
  | add _ _ _ _ a b => rw [map_add];exact (coneSpace S c).add_mem a b
  | smul t _ _ a => rw [map_smul];exact (coneSpace S c).smul_mem t a

#print axioms OsReflection.turns_cone
#print axioms OsReflection.rotated_support
#print axioms OsReflection.sum_inside
#print axioms OsReflection.spin_cone
end OsReflection
