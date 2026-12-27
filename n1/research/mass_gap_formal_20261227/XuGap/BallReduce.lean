import XuGap.BallSquare

/-!
# Reduction to the energy band and the actual compressed first variation
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}

theorem Superalgebra.real_preserve (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) (x : D) (h : P e x = (x : H)) :
    P e (G.realQ z x) = (G.realQ z x : H) := by
  simp only [realQ,realCharge,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,map_add,map_smul,(G.preserve r he h 0).1,(G.preserve r he h 1).1,
    (G.preserve r he h 0).2,(G.preserve r he h 1).2]

theorem Superalgebra.real_reduce (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) (x : D) :
    P e (G.realQ z x) = (G.realQ z (r.core he x) : H) := by
  apply ext_inner_left ℂ
  intro y
  rw [← r.hermitian e he,← G.real_preserve r he z (r.core he x) (r.core_fixed he x),
    ← r.hermitian e he]
  change ⟪r.core he y,G.realQ z x⟫_ℂ = ⟪r.core he y,G.realQ z (r.core he x)⟫_ℂ
  rw [← G.real_hermitian,← G.real_hermitian]
  change _ = ⟪(G.realQ z (r.core he y) : H),P e x⟫_ℂ
  rw [← r.hermitian e he,G.real_preserve r he z (r.core he y) (r.core_fixed he y)]
  rfl

theorem Superalgebra.real_inside (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) (x : H) :
    r.core he (G.realCut r he z x) = G.realQ z (r.core he x) :=
  Subtype.ext (G.real_preserve r he z _ (r.core_fixed he x))

theorem Superalgebra.cut_square (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) (x : H) :
    (G.realCut r he z * G.realCut r he z) x = (2:ℂ) • (G.nullP z (r.core he x) : H) := by
  rw [ContinuousLinearMap.mul_apply,G.real_cut_core,G.real_inside,← Module.End.mul_apply,
    G.real_square,LinearMap.smul_apply,Submodule.coe_smul]

theorem Superalgebra.real_first (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) (A : Module.End ℂ D) (B : H →L[ℂ] H)
    (hb : ∀ x : H, B x = P e (A (r.core he x))) (x : H) :
    bandAct (G.realCut r he z) false B x =
      descentPhase • P e (gradedAction (G.realQ z) false A (r.core he x)) := by
  change (descentPhase • (G.realCut r he z * B - B * G.realCut r he z) : H →L[ℂ] H) x = _
  have g (y : D) : r.core he (P e y) = r.core he y := Subtype.ext (r.idem e he y)
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,hb,hb,G.real_cut_core,g,G.real_inside,
    gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    Submodule.coe_sub,map_sub,G.real_reduce r he z]

theorem EnergyCut.unit (r : EnergyCut S P) (he : 0 ≤ e) (hu : e ≤ 1) (x : H) :
    ‖(1+S) (r.core he x)‖ ≤ 2*‖x‖ := by
  rw [LinearMap.add_apply,Module.End.one_apply]
  refine (norm_add_le _ _).trans ?_
  linarith [r.low e he _ (r.core_fixed he x),r.core_contract he x,
    mul_le_of_le_one_left (norm_nonneg (r.core he x)) hu]

#print axioms XuGap.Superalgebra.real_preserve
#print axioms XuGap.Superalgebra.real_reduce
#print axioms XuGap.Superalgebra.real_inside
#print axioms XuGap.Superalgebra.cut_square
#print axioms XuGap.Superalgebra.real_first
#print axioms XuGap.EnergyCut.unit

end XuGap
