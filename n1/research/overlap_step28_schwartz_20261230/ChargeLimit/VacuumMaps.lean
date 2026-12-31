import ChargeLimit.VacuumBounds
import ChargeLimit.PartialImages

/-! Bounded maps from the invariant subspace into the original
Hilbert space, defined using the adjoint on the polynomial domain.
The resulting vectors need not lie in that domain. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} (W : SectorBase T)

structure Family where
  apply : Word → Fixed W →L[ℂ] T.H
  image : ∀ (w : Word) (x : Fixed W), Image (reverseProduct T w) x (apply w x)

theorem family_iff : Nonempty (Family W) ↔ BoundedRows W := by
  constructor
  · rintro ⟨F⟩ w
    let A := (F.apply w).adjoint
    refine ⟨‖A‖,norm_nonneg _,fun p => ?_⟩
    have he : project W (reverseProduct T w p) = A p := by
      apply ext_inner_left ℂ
      intro x
      rw [project,(translations W).inner_P,← F.image w x p]
      exact (ContinuousLinearMap.adjoint_inner_right (F.apply w) x p).symm
    rw [he]
    exact A.le_opNorm _
  intro h
  have hi (w : Word) : ∃ A : Fixed W →L[ℂ] T.H, ∀ x : Fixed W,
      Image (reverseProduct T w) x (A x) := by
    obtain ⟨C,_,hc⟩ := h w
    let a := (project W).toLinearMap.comp (T.domain.subtype.comp (reverseProduct T w))
    let b := a.mkContinuous C hc
    let L := b.extend T.domain.subtypeL
    have hd : DenseRange T.domain.subtypeL := (domain_dense W).mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
    refine ⟨L.adjoint,fun x p => ?_⟩
    have he : L p = project W (reverseProduct T w p) :=
      b.extend_eq hd T.domain.subtypeₗᵢ.isometry.isUniformInducing p
    rw [ContinuousLinearMap.adjoint_inner_left,he,project,(translations W).inner_P]
  choose A hA using hi
  exact ⟨⟨A,hA⟩⟩

namespace Family
variable {W} (F : Family W)

lemma on_vacuum (w : Word) : F.apply w (omega W) = (vec (kinBase W) w:T.H) :=
  (F.image w _).unique W ((product_adj (kinBase W) w).symm (vacuum (kinBase W)))

lemma empty (x : Fixed W) : F.apply [] x = (x:T.H) :=
  (F.image [] x).unique W fun _ => rfl

def lift : Formal →ₗ[ℂ] (Fixed W →L[ℂ] T.H) := Finsupp.linearCombination ℂ F.apply

@[simp] lemma lift_ket (w : Word) : F.lift (ket w) = F.apply w := by
  simp [lift,ket]

lemma lift_vacuum (v : Formal) :
    F.lift v (omega W) = Realization.evaluation (kinBase W) v := by
  induction v using atom_induction with
  | hz => simp
  | ha _ _ ih ik => simp only [map_add,add_apply,ih,ik]
  | hs z w => simp only [map_smul,smul_apply,lift_ket,
      Realization.evaluation_ket,on_vacuum]

def matrix (w : Word) : Fixed W →L[ℂ] Fixed W := (project W).comp (F.apply w)

lemma matrix_apply (w : Word) (x : Fixed W) : F.matrix w x = project W (F.apply w x) := rfl

lemma matrix_empty : F.matrix [] = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [matrix_apply,empty]
  exact (translations W).P_fixed _

lemma matrix_vacuum (w : Word) : F.matrix w (omega W) = projectedWord W w := by
  rw [matrix_apply,on_vacuum]
  rfl

end Family
end ChargeLimit.Vacua
