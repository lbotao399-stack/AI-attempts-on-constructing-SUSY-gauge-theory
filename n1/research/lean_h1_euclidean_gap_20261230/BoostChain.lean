import LineClustering

/-!
# Composition and continuity of the supplied pure boosts
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap

theorem boost_product (n : Spatial) (hn : ‖n‖ = 1) (u v : ℝ)
    (x : FourMomentum) :
    rapidityMap n u (rapidityMap n v x) = rapidityMap n (u*v) x := by
  have aux : ⟪(rapidityMap n v x).2,n⟫_ℝ =
      ((x.1 + ⟪x.2,n⟫_ℝ)/v - v*(x.1 - ⟪x.2,n⟫_ℝ))/2 := by
    simp only [rapidityMap,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    ring
  have em : (rapidityMap n v x).1 - ⟪(rapidityMap n v x).2,n⟫_ℝ =
      v*(x.1 - ⟪x.2,n⟫_ℝ) := by
    rw [aux]
    simp only [rapidityMap]
    ring
  have ep : (rapidityMap n v x).1 + ⟪(rapidityMap n v x).2,n⟫_ℝ =
      (x.1 + ⟪x.2,n⟫_ℝ)/v := by
    rw [aux]
    simp only [rapidityMap]
    ring
  rw [rapidityMap,em,ep,aux]
  rw [div_div, mul_comm v u]
  simp only [rapidityMap,mul_assoc,add_assoc,← add_smul]
  congr 3
  ring

theorem rapidity_one (n : Spatial) (x : FourMomentum) : rapidityMap n 1 x = x := by
  apply Prod.ext
  · simp only [rapidityMap]
    ring
  · simp only [rapidityMap]
    rw [show ((x.1 + ⟪x.2,n⟫_ℝ) / 1 - 1 * (x.1 - ⟪x.2,n⟫_ℝ)) / 2 - ⟪x.2,n⟫_ℝ = 0 by ring,
      zero_smul,add_zero]

theorem boost_continuous (n : Spatial) (x : FourMomentum) :
    Continuous (fun a : ℝ => rapidityMap n (Real.exp a) x) := by
  unfold rapidityMap
  dsimp only
  fun_prop (disch := exact fun a => (Real.exp_pos a).ne')

#print axioms XuGap.boost_product
#print axioms XuGap.rapidity_one
#print axioms XuGap.boost_continuous
end XuGap
