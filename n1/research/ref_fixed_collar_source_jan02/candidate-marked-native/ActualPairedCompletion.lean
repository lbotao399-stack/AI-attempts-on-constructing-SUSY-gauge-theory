import NativeLinkedWedge
import XuGap.ActualU2QuaternionicBasis
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
set_option autoImplicit false
noncomputable section
namespace Paper.ActualPairedCompletion
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open XuGap.ActualU2QuaternionicBasis
open scoped InnerProductSpace
variable (N : ℕ+)

/-- Preserve the supplied occupied GoodPairs and independently complete
its orthogonal complement with the same exact antiunitary. -/
lemma complement_invariant (S : Submodule ℂ (Euc N))
    (hS : ∀ x∈S, antiunitary N x∈S) :
    ∀ x∈Sᗮ, antiunitary N x∈Sᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hy' : -antiunitary N y∈S := S.neg_mem (hS y hy)
  have he : antiunitary N (-antiunitary N y)=y := by
    rw [antiunitary_neg,antiunitary_square,neg_neg]
  rw [←he,antiunitary_inner,hx _ hy',star_zero]

/-- Concatenate the actual pair lists; no determinant phase choice. -/
lemma append_full (S : Submodule ℂ (Euc N))
    (L K : List (Euc N×Euc N))
    (hL : GoodPairs (antiunitary N) S L)
    (hK : GoodPairs (antiunitary N) Sᗮ K) :
    GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) (L++K) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact ⟨Submodule.mem_top,Submodule.mem_top,(hL.1 z hz).2.2⟩
    · exact ⟨Submodule.mem_top,Submodule.mem_top,(hK.1 z hz).2.2⟩
  · rw [List.pairwise_append]
    refine ⟨hL.2.1,hK.2.1,?_⟩
    intro x hx y hy
    have h₁ := hL.1 x hx
    have h₂ := hK.1 y hy
    exact ⟨S.inner_right_of_mem_orthogonal h₁.1 h₂.1,
      S.inner_right_of_mem_orthogonal h₁.1 h₂.2.1,
      S.inner_right_of_mem_orthogonal h₁.2.1 h₂.1,
      S.inner_right_of_mem_orthogonal h₁.2.1 h₂.2.1⟩
  · have hset : {u:Euc N|u∈pairFlat (L++K)} =
        {u:Euc N|u∈pairFlat L} ∪ {u:Euc N|u∈pairFlat K} := by
      ext x
      simp [pairFlat,List.flatMap_append,List.mem_append]
    rw [hset,Submodule.span_union,hL.2.2,hK.2.2]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Actual source complement, at precisely the original nonzero
physical cutoff. No physical overlap inverse is required. -/
theorem complete_actual (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U≠0)
    (L : List (Euc N×Euc N)) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L) :
    ∃ K : List (Euc N×Euc N),
      GoodPairs (antiunitary N) (occupiedRange N U)ᗮ K ∧
        GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) (L++K) := by
  obtain ⟨K,hK⟩ := quaternionic_basis_exists (antiunitary N)
    (antiunitary_square N) (antiunitary_neg N) (antiunitary_inner N)
    (occupiedRange N U)ᗮ
    (complement_invariant N _ (occupiedRange_invariant N β hc U hw))
  exact ⟨K,hK,append_full N _ L K hL hK⟩

/-- Flatten the pair list without changing either pair order or the
internal order. Access by a finite pair label makes the subsequent
unitary matrix columns literal rather than existentially permuted. -/
def column (L : List (Euc N×Euc N)) (i : Fin L.length × Fin 2) : Euc N :=
  if i.2=0 then (L.get i.1).1 else (L.get i.1).2

lemma columns_orthonormal (S : Submodule ℂ (Euc N))
    (L : List (Euc N×Euc N)) (hL : GoodPairs (antiunitary N) S L) :
    Orthonormal ℂ (column N L) := by
  rw [orthonormal_iff_ite]
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b
    have hh := hL.1 (L.get a) (List.get_mem _ _)
    have hrev : ⟪(L.get a).2,(L.get a).1⟫_ℂ=0 :=
      inner_eq_zero_symm.mp hh.2.2.2.2.2
    fin_cases i <;> fin_cases j <;>
      simp [column,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2,hrev]
  · rcases lt_or_gt_of_ne h with hab|hba
    · have hh := List.pairwise_iff_getElem.mp hL.2.1 a.val b.val a.isLt b.isLt hab
      fin_cases i <;> fin_cases j <;>
        simp [column,h,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
    · have hh := List.pairwise_iff_getElem.mp hL.2.1 b.val a.val b.isLt a.isLt hba
      fin_cases i <;> fin_cases j <;>
        simp [column,h,inner_eq_zero_symm.mp hh.1,inner_eq_zero_symm.mp hh.2.1,
          inner_eq_zero_symm.mp hh.2.2.1,inner_eq_zero_symm.mp hh.2.2.2]

lemma column_range (L : List (Euc N×Euc N)) :
    Set.range (column N L) = {u:Euc N|u∈pairFlat L} := by
  ext u
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨L.get a,List.get_mem _ _,?_⟩
    fin_cases b <;> simp [column]
  · intro hu
    obtain ⟨p,hp,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hp
    simp only [List.mem_cons,List.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨(a,0),by simp [column,ha]⟩
    · exact ⟨(a,1),by simp [column,ha]⟩

/-- Full completion has exactly the native pair count. This is derived
from the explicit orthonormal basis, not an assumed rank. -/
lemma full_count (L : List (Euc N×Euc N))
    (hL : GoodPairs (antiunitary N) (⊤ : Submodule ℂ (Euc N)) L) :
    L.length=pairCount N.val := by
  let b := Module.Basis.mk (columns_orthonormal N _ L hL).linearIndependent
      (by rw [column_range N L,hL.2.2])
  have h := Module.finrank_eq_card_basis b
  rw [finrank_euclideanSpace, ←Fintype.card_congr (pairToSlot N.val),
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin] at h
  omega

end Paper.ActualPairedCompletion
