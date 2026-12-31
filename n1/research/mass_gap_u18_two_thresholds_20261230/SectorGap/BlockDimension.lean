import SectorGap.BlockGauge
import SectorGap.BlockScale

/-!
# Removal of the scalar coefficient and weight preservation

The scalar can be subtracted before the final change of units. This
is needed because the prescribed regulator has no constant letter.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick

def constant : Raw →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ (fun _ => 0)

def clean : Raw →ₗ[ℂ] Raw :=
  LinearMap.id - constant.toLinearMap.smulRight (1 : Raw)

theorem clean_apply (P : Raw) : clean P = P - constant P • (1 : Raw) := rfl

theorem clean_nil : clean 1 = 0 := by rw [clean_apply,map_one,one_smul,sub_self]

theorem clean_cons (p : Factor) (l : List Factor) : clean (word (p :: l)) = word (p :: l) := by
  rw [clean_apply,word_cons,map_mul,constant,FreeAlgebra.lift_ι_apply,zero_mul,zero_smul,sub_zero]

theorem clean_turn (u : SU2) (P : Raw) : clean (turn u P) = turn u (clean P) := by
  have k : constant.comp (turn u) = constant := by
    apply FreeAlgebra.hom_ext
    funext p
    simp only [Function.comp_apply,AlgHom.comp_apply,turned,map_sum,map_smul,constant,
      FreeAlgebra.lift_ι_apply,smul_zero,Finset.sum_const_zero]
  have e : constant (turn u P) = constant P := DFunLike.congr_fun k P
  rw [clean_apply,e,clean_apply,map_sub,map_smul,map_one]

theorem clean_pieces {l : List Factor} {k : ℕ} (hl : wordWeight l ≤ k)
    {P : Raw} (h : P ∈ pieces l) : clean P ∈ rawDim k := by
  unfold pieces at h
  induction h using Submodule.span_induction with
  | mem Q a =>
    obtain ⟨u,e,rfl⟩ := a
    cases u with
    | nil => rw [word_nil,clean_nil]; exact zero_mem _
    | cons p u =>
      rw [clean_cons]
      exact Submodule.subset_span ⟨p :: u,by simp,(cost e).trans hl,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add A B _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c A _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem clean_correct {k : ℕ} {P : Raw} (h : P ∈ rawDim k) : clean (correct P) ∈ rawDim k := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q a =>
    obtain ⟨l,_,e,rfl⟩ := a
    rw [correct_word]
    exact clean_pieces e (pieces_build l)
  | zero => rw [map_zero,map_zero]; exact zero_mem _
  | add A B _ _ ha hb => rw [map_add,map_add]; exact add_mem ha hb
  | smul c A _ ha => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ha

def convertAt (a : ℝ) : Raw →ₗ[ℂ] Raw :=
  (scaleBy a 1).toLinearMap ∘ₗ clean ∘ₗ correct ∘ₗ (scaleBy a (-1)).toLinearMap

theorem convert_apply (a : ℝ) (P : Raw) :
    convertAt a P = scaleBy a 1 (clean (correct (scaleBy a (-1) P))) := rfl

theorem convert_turn (a : ℝ) (u : SU2) (P : Raw) :
    convertAt a (turn u P) = turn u (convertAt a P) := by
  rw [convert_apply,scaleBy_turn,correct_turn,clean_turn,scaleBy_turn,convert_apply]

theorem scale_raw {a : ℝ} (ha : 0 < a) (s : ℝ) {k : ℕ} {P : Raw}
    (h : P ∈ rawDim k) : scaleBy a s P ∈ rawDim k := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,m,d,rfl⟩ := e
    rw [scaleBy_word ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,m,d,rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add A B _ _ x y => rw [map_add]; exact add_mem x y
  | smul c A _ x => rw [map_smul]; exact Submodule.smul_mem _ _ x

theorem convert_dim {a : ℝ} (ha : 0 < a) {k : ℕ} {P : Raw}
    (h : P ∈ polyDim k) : convertAt a P ∈ polyDim k :=
  ⟨scale_raw ha 1 (clean_correct (scale_raw ha (-1) h.1)),
    fun u => by rw [← convert_turn,h.2 u]⟩

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.clean_pieces
#print axioms SectorGap.LocalOrder.Wick.clean_correct
#print axioms SectorGap.LocalOrder.Wick.convert_turn
#print axioms SectorGap.LocalOrder.Wick.convert_dim
