import Su2Joint.Price

/-! Source tags and physical rows are disjoint exterior generators. Inserting a physical polynomial without tags preserves its norm. -/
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

def physicalRows (I J : Type) : Test I →ₗ[ℂ] Test (I ⊕ J) :=
  (combine I J).comp (LinearMap.inl ℂ _ _)

def tagRows (I J : Type) : Test J →ₗ[ℂ] Test (I ⊕ J) :=
  (combine I J).comp (LinearMap.inr ℂ _ _)

theorem exterior_map (s : Size I) (t : Size K) (T : Test I →ₗ[ℂ] Test K)
    (h : ∀ u, t.cost (T u) ≤ s.cost u) (p : Bra I) :
    exterior t (ExteriorAlgebra.map T p) ≤ exterior s p := by
  apply le_cost
  intro x hx
  induction hx with
  | zero => rw [map_zero,exterior_zero]
  | add _ _ a b => rw [map_add]; exact (exterior_add _ _ _).trans (add_le_add a b)
  | scale z _ a =>
    rw [map_smul,exterior_scale]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  | wedge f =>
    rw [blade,ExteriorAlgebra.map_apply_ιMulti]
    exact (Decomposition.wedge (s:=t) (T ∘ f)).bound.trans
      (Finset.prod_le_prod (fun i _ => t.nonneg _) (fun i _ => h _))

variable [Fintype I] [Fintype J] (ρ : Weights J)

theorem tag_free (u : Test I) :
    (rowSize I ρ (h:=2) (by norm_num)).cost (physicalRows I J u) = 2 * len u := by
  change 2 * len u + tagCost ρ 0 = _
  simp [tagCost]

theorem tag_unit [DecidableEq J] (j : J) :
    (rowSize I ρ (h:=2) (by norm_num)).cost (tagRows I J (Pi.single j 1)) = ρ.value j := by
  change 2 * len (0:Test I) + tagCost ρ (Pi.single j 1) = _
  have h0 : len (0 : Test I) = 0 := by
    rw [← sq_eq_zero_iff,len_sq]; simp
  rw [h0,mul_zero,zero_add,tagCost,Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem tag_embedding (p : Bra I) :
    exterior (rowSize I ρ (h:=2) (by norm_num)) (ExteriorAlgebra.map (physicalRows I J) p) =
      exterior (spinSize I (h:=2) (by norm_num)) p := by
  apply le_antisymm (exterior_map _ _ _ (fun u => (tag_free ρ u).le) _)
  have he : ExteriorAlgebra.map (spin I J) (ExteriorAlgebra.map (physicalRows I J) p) = p := by
    rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,
      show (spin I J).comp (physicalRows I J) = LinearMap.id from rfl,ExteriorAlgebra.map_id]
    rfl
  apply le_trans _ (exterior_map (rowSize I ρ (h:=2) (by norm_num)) (spinSize I (h:=2) (by norm_num)) (spin I J)
    (fun u => le_add_of_nonneg_right (tag_nonneg ρ (tags I J u))) _)
  rw [he]

end XuGap.Su2Construction.Joint
end
