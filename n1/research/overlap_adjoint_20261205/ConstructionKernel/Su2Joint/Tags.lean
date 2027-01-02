import Su2Joint.Contraction

/-! A physical spinor row and independently weighted source tags. The weights enter only the norm, never the polynomial or the blocking map. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J K : Type}

structure Weights (J : Type) where
  value : J → ℝ
  positive : ∀ j, 0 < value j

def spin (I J : Type) : Test (I ⊕ J) →ₗ[ℂ] Test I where
  toFun u i := u (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tags (I J : Type) : Test (I ⊕ J) →ₗ[ℂ] Test J where
  toFun u j := u (Sum.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def combine (I J : Type) : Test I × Test J →ₗ[ℂ] Test (I ⊕ J) where
  toFun u := Sum.elim u.1 u.2
  map_add' _ _ := by funext x; cases x <;> rfl
  map_smul' _ _ := by funext x; cases x <;> rfl

def withTags (T : Test I →ₗ[ℂ] Test K) (J : Type) :
    Test (I ⊕ J) →ₗ[ℂ] Test (K ⊕ J) :=
  (combine K J).comp ((T.comp (spin I J)).prod (tags I J))

variable [Fintype J] (ρ : Weights J)

def tagCost (v : Test J) := ∑ j, ρ.value j * ‖v j‖

theorem tag_nonneg (v : Test J) : 0 ≤ tagCost ρ v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ρ.positive i).le (norm_nonneg _)

theorem tag_entry (v : Test J) (i : J) : ρ.value i * ‖v i‖ ≤ tagCost ρ v :=
  Finset.single_le_sum (fun j _ => mul_nonneg (ρ.positive j).le (norm_nonneg (v j)))
    (Finset.mem_univ i)

variable (I) [Fintype I] {h : ℝ}

def rowSize (hh : 0 < h) : Size (I ⊕ J) where
  cost u := h * len (spin I J u) + tagCost ρ (tags I J u)
  nonneg u := add_nonneg (mul_nonneg hh.le (len_nonneg _)) (tag_nonneg _ _)
  control := by
    let M := ∑ j, (ρ.value j)⁻¹
    have hm : 0 ≤ M := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (ρ.positive j).le
    refine ⟨1 + h⁻¹ + M,by have := inv_pos.mpr hh; linarith,fun u i => ?_⟩
    have hb := tag_nonneg ρ (tags I J u)
    have hf := mul_nonneg hh.le (len_nonneg (spin I J u))
    cases i with
    | inl k =>
      apply le_trans (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (spin I J u)) k)
      have he : h⁻¹ * (h * len (spin I J u)) = len (spin I J u) := inv_mul_cancel_left₀ hh.ne' _
      exact he.symm.le.trans (mul_le_mul (by linarith) (le_add_of_nonneg_right hb) hf
        (by have := inv_pos.mpr hh; linarith))
    | inr k =>
      have he : (ρ.value k)⁻¹ ≤ M := Finset.single_le_sum
        (fun j _ => inv_nonneg.mpr (ρ.positive j).le) (Finset.mem_univ k)
      change ‖tags I J u k‖ ≤ _
      rw [← inv_mul_cancel_left₀ (ρ.positive k).ne' ‖tags I J u k‖]
      have hpos := inv_pos.mpr hh
      exact mul_le_mul (by linarith) ((tag_entry ρ _ k).trans (le_add_of_nonneg_left hf))
        (mul_nonneg (ρ.positive _).le (norm_nonneg _)) (by linarith)

def spinSize (hh : 0 < h) : Size I where
  cost u := h * len u
  nonneg u := mul_nonneg hh.le (len_nonneg _)
  control := by
    refine ⟨max 1 h⁻¹,le_max_left _ _,fun u i => ?_⟩
    have he : h⁻¹ * (h * len u) = len u := inv_mul_cancel_left₀ hh.ne' _
    exact (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm u) i).trans
      (he.symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg hh.le (len_nonneg _))))

end XuGap.Su2Construction.Joint
end
