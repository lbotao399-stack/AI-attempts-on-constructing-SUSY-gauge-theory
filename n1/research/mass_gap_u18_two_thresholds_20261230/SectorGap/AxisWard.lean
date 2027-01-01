import LatticeDag.PairConstant
import SectorGap.AxisLift

/-!
# An arbitrary chiral label in the second slot

The spinor inversion below extends LatticeDag.PairConstant.der_phi_label
to an arbitrary right label. Only the left label has to be the named
scalar for the vacuum Ward identity.
-/

noncomputable section
local instance (priority := 2000) measureAxisWard : MeasurableSpace GoT.E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open scoped InnerProductSpace
open LatticeDag LatticeDag.Charges LatticeDag.FieldNodes LatticeDag.Xi Point

variable {T : Theory} {X : T.L}

theorem chiral_der (la : LabelAlgebraT T) (a0 : (T.a : ℂ) ≠ 0)
    (closed : ∀ β, T.δb β X = 0) (μ : Fin 4) :
    ∃ V W : T.L, T.der μ X = T.δb 0 V + T.δb 1 W := by
  have d (α β : Fin 2) : ∑ ν, tm ν α β • T.der ν X = T.δb β ((T.a : ℂ)⁻¹ • T.δ α X) := by
    have m := la.mixed α β X
    rw [closed, map_zero, zero_add] at m
    rw [map_smul, m, smul_smul, inv_mul_cancel₀ a0, one_smul]
    rfl
  obtain ⟨t00,t01,t10,t11⟩ := GoT.VS.tm_sum fun ν => T.der ν X
  obtain ⟨k0,k1,k2,k3⟩ := GoT.VS.solve (T.δb 0) (T.δb 1) _ _ _ _ _ _
    (t00.symm.trans (d 0 0)) (t01.symm.trans (d 0 1))
    (t10.symm.trans (d 1 0)) (t11.symm.trans (d 1 1))
  fin_cases μ
  · exact k0
  · exact k1
  · exact k2
  · exact k3

theorem ward_der (ca : ChargeActionT T) (ch : ChiralLabelsT T)
    (la : LabelAlgebraT T) (a0 : (T.a : ℂ) ≠ 0) (closed : ∀ β, T.δb β X = 0)
    (μ : Fin 4) : Continues T ![T.φ,T.der μ X] (fun _ => 0) := by
  obtain ⟨V,W,h⟩ := chiral_der la a0 closed μ
  refine ⟨differentiableOn_const 0, fun f _ => ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Module.End.mul_apply]
  change Tendsto (fun ε : ℝ => ∫ x : Fin 2 → E4, (0 : ℂ) * ∏ j, f j (x j))
    (𝓝[>] 0) (𝓝 ⟪(T.Ω : T.H), (T.field T.φ (f 0) (T.field (T.der μ X) (f 1) T.Ω) : T.H)⟫_ℂ)
  simp only [h, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right,
    PairConstant.ward_right ca ch, add_zero, zero_mul, integral_zero]
  exact tendsto_const_nhds

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.chiral_der
#print axioms SectorGap.AxisTest.ward_der
