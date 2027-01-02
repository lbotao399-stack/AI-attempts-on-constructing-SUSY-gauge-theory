import OneChoice.Split
import LatticeDag.OneMap

/-! Lift all classical labels to gauge invariant polynomials at once.
The successive complements need not be orthogonal or nested. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

structure Lifts (M : Label →ₗ[ℂ] Raw) : Prop where
  right : ∀ V, classicalZero.mkQ (M V) = V.val
  degree : ∀ n, ∀ V ∈ Label.dim n, M V ∈ polyDim n

theorem Lifts.injective {M : Label →ₗ[ℂ] Raw} (h : Lifts M) :
    Function.Injective M := by
  intro V W e
  exact Subtype.ext ((h.right V).symm.trans ((congrArg classicalZero.mkQ e).trans (h.right W)))

theorem lift_degree (n : ℕ) :
    ∃ J : Label →ₗ[ℂ] Raw, ∀ V ∈ Label.dim n,
      J V ∈ polyDim n ∧ classicalZero.mkQ (J V) = V.val := by
  let q : polyDim n →ₗ[ℂ] labelsUpTo n :=
    (classicalZero.mkQ.domRestrict (polyDim n)).codRestrict (labelsUpTo n)
      fun P => Submodule.mem_map_of_mem P.property
  have onto : Function.Surjective q := by
    rintro ⟨W,hW⟩
    obtain ⟨P,hP,e⟩ := hW
    exact ⟨⟨P,hP⟩, Subtype.ext e⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  obtain ⟨p,⟨mem,idOn⟩,_,_⟩ := exists_proj n
  let r : Label →ₗ[ℂ] labelsUpTo n :=
    (labels.subtype ∘ₗ p).codRestrict (labelsUpTo n) (fun V => mem V)
  refine ⟨(polyDim n).subtype ∘ₗ s ∘ₗ r,fun V hV => ⟨(s (r V)).property,?_⟩⟩
  have e : q (s (r V)) = r V := LinearMap.congr_fun hs (r V)
  exact (congrArg Subtype.val e).trans (congrArg Subtype.val (idOn V hV))

theorem lift_parts (Q : ℕ → Label →ₗ[ℂ] Label) (V : Label) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), OneChoice.part Q k V = Q n V := by
  induction n with
  | zero => simp [OneChoice.part]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change Q n V + (Q (n+1) V - Q n V) = _
    abel

theorem lift_all : ∃ M : Label →ₗ[ℂ] Raw, Lifts M := by
  choose J hJ using lift_degree
  obtain ⟨Q,hQ,hid⟩ := OneChoice.exists_projection Label.dim
  have steps : OneChoice.Steps Label.dim Q :=
    ⟨fun _ _ h => dim_mono h,exists_dim,hQ,hid⟩
  refine ⟨steps.glue J,?_,?_⟩
  · intro V
    obtain ⟨n,hV⟩ := exists_dim V
    rw [steps.glue_eq J hV,map_sum]
    calc
      _ = ∑ k ∈ Finset.range (n+1), labels.subtype (OneChoice.part Q k V) :=
        Finset.sum_congr rfl fun k _ => (hJ k _ (steps.part_mem k V)).2
      _ = V.val := by rw [← map_sum,lift_parts,hid n V hV]; rfl
  · intro n V hV
    rw [steps.glue_eq J hV]
    exact (polyDim n).sum_mem fun k hk =>
      polyDim_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (hJ k _ (steps.part_mem k V)).1

#print axioms XuGap.SelectedSector.Lifts
#print axioms XuGap.SelectedSector.Lifts.injective
#print axioms XuGap.SelectedSector.lift_degree
#print axioms XuGap.SelectedSector.lift_parts
#print axioms XuGap.SelectedSector.lift_all
end XuGap.SelectedSector
