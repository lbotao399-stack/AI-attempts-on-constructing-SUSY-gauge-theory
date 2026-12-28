import ChainSpin

/-!
# Two independent magnetic planes and their product dimension
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (A : Submodule ℂ (Line ι)) (B : Submodule ℂ (Line κ))

def col (u : Line (ι × κ)) (j : κ) : Line ι := asSite.symm fun i => u (i,j)
def row (u : Line (ι × κ)) (i : ι) : Line κ := asSite.symm fun j => u (i,j)

def holdFirst (u : Line (ι × κ)) : Line (ι × κ) :=
  asSite.symm fun x => (A.orthogonalProjection (col u x.2) : Line ι) x.1

def holdSecond (u : Line (ι × κ)) : Line (ι × κ) :=
  asSite.symm fun x => (B.orthogonalProjection (row u x.1) : Line κ) x.2

def recordColumn (u : Line (ι × κ)) : (A →ₗ[ℂ] ℂ) →ₗ[ℂ] Line κ where
  toFun f := asSite.symm fun j => f (A.orthogonalProjection (col u j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twoPlanes : Line (ι × κ) →ₗ[ℂ] ((A →ₗ[ℂ] ℂ) →ₗ[ℂ] B) where
  toFun u := B.orthogonalProjection.toLinearMap.comp (recordColumn A u)
  map_add' u v := by
    apply LinearMap.ext
    intro f
    change B.orthogonalProjection (recordColumn A (u+v) f) =
      B.orthogonalProjection (recordColumn A u f) + B.orthogonalProjection (recordColumn A v f)
    rw [←map_add]
    congr 1
    apply PiLp.ext
    intro j
    change f (A.orthogonalProjection (col u j + col v j)) = _ + _
    rw [map_add,map_add]
    rfl
  map_smul' c u := by
    apply LinearMap.ext
    intro f
    change B.orthogonalProjection (recordColumn A (c • u) f) =
      c • B.orthogonalProjection (recordColumn A u f)
    rw [←map_smul]
    congr 1
    apply PiLp.ext
    intro j
    change f (A.orthogonalProjection (c • col u j)) = c • f (A.orthogonalProjection (col u j))
    rw [map_smul,map_smul]

theorem planes_rank :
    finrank ℂ ((A →ₗ[ℂ] ℂ) →ₗ[ℂ] B) = finrank ℂ A * finrank ℂ B := by
  rw [Module.finrank_linearMap,Module.finrank_linearMap,Module.finrank_self,mul_one]

theorem product_inner_rows (u v : Line (ι × κ)) :
    ⟪u,v⟫_ℂ = ∑ i, ⟪row u i, row v i⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [PiLp.inner_apply,row,put_eval]

theorem product_inner_cols (u v : Line (ι × κ)) :
    ⟪u,v⟫_ℂ = ∑ j, ⟪col u j, col v j⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,sum_comm]
  simp only [PiLp.inner_apply,col,put_eval]

theorem product_pythagoras (u : Line (ι × κ)) :
    ‖u‖^2 = ‖holdFirst A u‖^2 + ‖u - holdFirst A u‖^2 := by
  have o : ⟪holdFirst A u,u - holdFirst A u⟫_ℂ = 0 := by
    rw [product_inner_cols]
    apply sum_eq_zero
    intro j _
    exact (mem_orthogonal _ _).mp (A.sub_orthogonalProjection_mem_orthogonal (col u j))
      _ (A.orthogonalProjection (col u j)).property
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o
  rw [add_sub_cancel] at h
  simpa only [sq] using h

theorem lost_second (u : Line (ι × κ)) (h : twoPlanes A B u = 0) :
    ⟪holdFirst A u,holdSecond B u⟫_ℂ = 0 := by
  rw [product_inner_rows]
  apply sum_eq_zero
  intro i _
  let f : A →ₗ[ℂ] ℂ := (PiLp.projₗ 2 (fun _ : ι => ℂ) i).comp A.subtype
  have ht : B.orthogonalProjection (row (holdFirst A u) i) = 0 :=
    LinearMap.congr_fun h f
  exact inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp
    (orthogonalProjection_eq_zero_iff.mp ht) _ (B.orthogonalProjection (row u i)).property)

theorem failed_read (u : Line (ι × κ)) (h : twoPlanes A B u = 0) :
    ‖u‖^2 ≤ ‖u - holdFirst A u‖^2 + ‖u - holdSecond B u‖^2 := by
  have o : ⟪holdFirst A u,u - holdFirst A u⟫_ℂ = 0 := by
    rw [product_inner_cols]
    apply sum_eq_zero
    intro j _
    exact (mem_orthogonal _ _).mp (A.sub_orthogonalProjection_mem_orthogonal (col u j))
      _ (A.orthogonalProjection (col u j)).property
  rw [inner_sub_right,sub_eq_zero] at o
  have a := norm_inner_le_norm (𝕜:=ℂ) (holdFirst A u) (u - holdSecond B u)
  rw [inner_sub_right,lost_second A B u h,sub_zero,o,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at a
  nlinarith only [product_pythagoras A u,a,sq_nonneg (‖holdFirst A u‖-‖u - holdSecond B u‖)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.planes_rank
#print axioms XuGap.MagneticGrid.product_inner_rows
#print axioms XuGap.MagneticGrid.product_inner_cols
#print axioms XuGap.MagneticGrid.product_pythagoras
#print axioms XuGap.MagneticGrid.lost_second
#print axioms XuGap.MagneticGrid.failed_read
