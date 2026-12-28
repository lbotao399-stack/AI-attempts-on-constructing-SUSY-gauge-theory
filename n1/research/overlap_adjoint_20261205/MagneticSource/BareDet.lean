import BareProject

/-!
# A single complex determinant for an arbitrary second frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

def crossMatrix (u v : Fin m → Fields n) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ⟪u i,v j⟫_ℂ

theorem slater_cross (u v : Fin m → Fields n) (a : Orthonormal ℂ u) :
    ⟪filled (List.ofFn u),filled (List.ofFn v)⟫_ℂ = (crossMatrix u v).det := by
  let T := Fintype.linearCombination ℂ u
  let π := fun z : Fields n => T (fun i => ⟪u i,z⟫_ℂ)
  have p : ∀ t ∈ List.ofFn u, ∀ z, ⟪t,z⟫_ℂ = ⟪t,π z⟫_ℂ := by
    intro t ht z
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    simp [π,T,Fintype.linearCombination_apply,inner_sum,inner_smul_right,orthonormal_iff_ite.mp a]
  have b : columns T = List.ofFn u := by
    simp [columns,T,Fintype.linearCombination_apply_single]
  have z : ‖filled (List.ofFn u)‖ = 1 := by
    apply filled_norm
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact a.1 i
    · exact List.pairwise_ofFn.mpr fun i j e => a.2 e.ne
  have e := keep_pairings _ π p [] (List.ofFn v)
  rw [List.nil_append,List.nil_append,List.map_ofFn] at e
  rw [e]
  change _ = (crossMatrix u v).det
  have h := slater_det T (crossMatrix u v)
  rw [b] at h
  change filled (List.ofFn (π ∘ v)) = _ at h
  rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K,z]
  simp

theorem signed_cross (u v : Fin m → Fields n) (a : Orthonormal ℂ u)
    (e : Lines k ≃ Fin m)
    (b : ∀ i, u (e (i,1)) = gridJ physicalJ (u (e (i,0))))
    (c : ∀ i, v (e (i,1)) = gridJ physicalJ (v (e (i,0)))) :
    ⟪filled (List.ofFn u),filled (List.ofFn v)⟫_ℂ =
      (‖⟪filled (List.ofFn u),filled (List.ofFn v)⟫_ℂ‖:ℂ) := by
  rw [slater_cross u v a]
  refine ordered_sign _ e ?_
  intro i j
  unfold paired
  simp only [Matrix.submatrix_apply,crossMatrix,b,c,field_anti]
  refine ⟨?_,True.intro⟩
  rw [← field_anti,field_square,inner_neg_right,neg_neg]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slater_cross
#print axioms XuGap.MagneticGrid.signed_cross
