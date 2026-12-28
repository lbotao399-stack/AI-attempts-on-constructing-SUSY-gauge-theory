import ChartDerivative
import XuGap.TensorDistance

/-!
# Chiral matrix elements are constant under translations

Use the mixed anticommutators on the smooth domain in all four directions.
There is no spectral gap hypothesis.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

theorem chiral_momentum (S : Superalgebra D) (u : H) (w : D)
    (hu : ∀ i x, ⟪u,(S.bar i x : H)⟫_ℂ = 0) (hw : ∀ i, S.bar i w = 0)
    (j : Fin 4) : ⟪u,(S.P j w : H)⟫_ℂ = 0 := by
  let A : Module.End ℂ D →ₗ[ℂ] ℂ :=
    (innerSL ℂ u).toLinearMap.comp (D.subtype.comp (LinearMap.applyₗ (R := ℂ) w))
  have zero (i k : Fin 2) : A (D1.spin S.P (i,k)) = 0 := by
    change A (bispinor S.P i k) = 0
    have z : A ((2 : ℂ) • bispinor S.P i k) = 0 := by
      rw [← S.mixed,map_add]
      change ⟪u,(S.Q i (S.bar k w) : H)⟫_ℂ + ⟪u,(S.bar k (S.Q i w) : H)⟫_ℂ = 0
      rw [hw,map_zero,Submodule.coe_zero,inner_zero_right,hu,add_zero]
    rw [map_smul,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left two_ne_zero
  change A (S.P j) = 0
  rw [← D1.cart_spin S.P j,map_cartesian]
  unfold D1.cart
  split_ifs <;> simp only [zero,add_zero,sub_zero,smul_zero]

variable [CompleteSpace H] {L ι : Type} [Group L] [TopologicalSpace L]
  {J : JointSpectrum H} (Z : ContinuumSector J L ι)

theorem chiral_axis (u : H) (w : J.resolution.smooth)
    (hu : ∀ i x, ⟪u,(Z.fields.susy.bar i x : H)⟫_ℂ = 0)
    (hw : ∀ i, Z.fields.susy.bar i w = 0) (j : Fin 4) (r : ℝ) :
    ⟪u,J.move (r • axis j) w⟫_ℂ = ⟪u,(w:H)⟫_ℂ := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => ⟪u,J.move (s • axis j) w⟫_ℂ) 0 t := by
    have a := ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (Z.move_slope j w t)
    have b : ∀ i, Z.fields.susy.bar i (J.translate (t • axis j) w) = 0 := by
      intro i
      rw [Z.chargeAdj,hw]
      exact Subtype.ext (map_zero (J.move _) : J.move (t • axis j) 0 = 0)
    have k := chiral_momentum Z.fields.susy u _ hu b j
    rw [Z.momentum_shift] at k
    change ⟪u,J.move (t • axis j) (Z.fields.susy.P j w)⟫_ℂ = 0 at k
    change HasDerivAt (fun s : ℝ => ⟪u,J.move (s • axis j) w⟫_ℂ)
      ⟪u,Complex.I • J.move (t • axis j) (Z.fields.susy.P j w)⟫_ℂ t at a
    rwa [inner_smul_right,k,mul_zero] at a
  have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) r 0
  simpa only [zero_smul,J.move_zero,ContinuousLinearMap.one_apply] using h

theorem chiral_translation (u : H) (w : J.resolution.smooth)
    (hu : ∀ i x, ⟪u,(Z.fields.susy.bar i x : H)⟫_ℂ = 0)
    (hw : ∀ i, Z.fields.susy.bar i w = 0) (x : Momentum) :
    ⟪u,J.move x w⟫_ℂ = ⟪u,(w:H)⟫_ℂ := by
  have h (s : Finset (Fin 4)) :
      ⟪u,J.move (∑ j ∈ s, x j • axis j) w⟫_ℂ = ⟪u,(w:H)⟫_ℂ := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,J.move_zero,ContinuousLinearMap.one_apply]
    | @insert j s hj ih =>
      let y := ∑ k ∈ s, x k • axis k
      have b (i) : Z.fields.susy.bar i (J.translate y w) = 0 := by
        rw [Z.chargeAdj,hw]
        exact Subtype.ext (map_zero (J.move y))
      rw [Finset.sum_insert hj,J.move_add,ContinuousLinearMap.mul_apply]
      exact (chiral_axis Z u (J.translate y w) hu b j (x j)).trans ih
  simpa only [sum_axes] using h Finset.univ

#print axioms XuGap.EnergyUnits.chiral_momentum
#print axioms XuGap.EnergyUnits.chiral_axis
#print axioms XuGap.EnergyUnits.chiral_translation
end EnergyUnits
end XuGap
