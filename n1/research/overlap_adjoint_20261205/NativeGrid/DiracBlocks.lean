import NativePair

/-!
# Orthogonal sum of the two chiral singular-value bounds
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
variable {n : ℕ} {F : Op n} {c : ℝ}

theorem split_dirac (p : ∀ u, ((occupied F).orthogonalProjection u : Fields n) = onFields F u)
    (u : Fields n) :
    let x := plusProjection n u
    let y := u - x
    ‖bandDirac F u‖^2 = ‖onFields F x‖^2 + ‖y-onFields F y‖^2 := by
  intro x y
  have a : y-onFields F y ∈ (occupied F)ᗮ := by
    rw [←p]
    exact sub_orthogonalProjection_mem_orthogonal _
  have b : ⟪onFields F x,-(y-onFields F y)⟫_ℂ = 0 :=
    ((occupied F).mem_orthogonal _).mp ((occupied F)ᗮ.neg_mem a) _ (LinearMap.mem_range_self _ x)
  have e : onFields F u - (u-plusProjection n u) =
      onFields F x + -(y-onFields F y) := by
    dsimp only [y,x]
    rw [map_sub]
    abel
  rw [band_action,LinearIsometryEquiv.norm_map,e,
    sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ b,norm_neg,sq,sq]

theorem split_mass (u : Fields n) :
    ‖u‖^2 = ‖plusProjection n u‖^2 + ‖u-plusProjection n u‖^2 := by
  have h := norm_sq_eq_add_norm_sq_projection u (physicalPlus n)
  rw [orthogonalProjection_orthogonal] at h
  exact h

theorem plus_normal (u : Fields n) (h : u ∈ (missing F)ᗮ) :
    plusProjection n u ∈ (missing F)ᗮ ⊓ physicalPlus n := by
  refine ⟨?_,((physicalPlus n).orthogonalProjection u).property⟩
  change plusProjection n u ∈ (missing F)ᗮ
  rw [mem_orthogonal] at h ⊢
  intro x hx
  change ⟪x,((physicalPlus n).orthogonalProjection u : Fields n)⟫_ℂ = _
  rw [← (physicalPlus n).inner_orthogonalProjection_left_eq_right,
    orthogonalProjection_eq_self_iff.mpr hx.2,h x hx]

theorem full_floor (p : ∀ u, ((occupied F).orthogonalProjection u : Fields n) = onFields F u)
    (hc : 0 ≤ c)
    (a : ∀ x ∈ (missing F)ᗮ ⊓ physicalPlus n, c*‖x‖ ≤ ‖onFields F x‖)
    (b : ∀ y ∈ (physicalPlus n)ᗮ, c*‖y‖ ≤ ‖y-onFields F y‖)
    (u : Fields n) (h : u ∈ (missing F)ᗮ) :
    c*‖u‖ ≤ ‖bandDirac F u‖ := by
  let x := plusProjection n u
  let y := u - x
  have e : y ∈ (physicalPlus n)ᗮ := sub_orthogonalProjection_mem_orthogonal _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,split_mass u,mul_add,←mul_pow,←mul_pow,split_dirac p]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (a x (plus_normal _ h)) 2)
    (pow_le_pow_left₀ (by positivity) (b y e) 2)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.split_dirac
#print axioms XuGap.MagneticGrid.split_mass
#print axioms XuGap.MagneticGrid.plus_normal
#print axioms XuGap.MagneticGrid.full_floor
