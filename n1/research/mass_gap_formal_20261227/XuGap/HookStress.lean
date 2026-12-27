import XuGap.HookPhases

/-!
# Only one symmetric stress identity is required
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] {F : PointMultiplet G V τ}
    {L : V →ₛₗ[starRingEnd ℂ] V} {U : SpinStress V} {κ : ℝ}
    (h : FieldDagger F L) (ht : ∀ x y, L (U x y) = U x.swap y.swap)

include h in
theorem FieldDagger.polar_pair (b i : Fin 2) (z : WeylPair) :
    L (F.rightHook.pair b i (conj z)) = F.leftHook.pair b i z := by
  simp only [HookFrame.pair,HookFrame.q,HookFrame.j,spinEval,
    PointMultiplet.rightHook,PointMultiplet.leftHook,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,map_smulₛₗ,h.pair]
  simp

include h in
theorem FieldDagger.polar_derivative (b i : Fin 2) (z : WeylPair) :
    L (F.rightHook.p b (conj z) (F.rightHook.j i (conj z))) =
      F.leftHook.p b z (F.leftHook.j i z) := by
  simp only [HookFrame.p,HookFrame.j,spinEval,
    PointMultiplet.rightHook,PointMultiplet.leftHook,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,map_smulₛₗ,h.derivative,h.current]
  simp

include ht in
theorem stressEval_conj (i b : Fin 2) (z : WeylPair) :
    L (stressEval U i b (conj z)) = stressEval (fun x y => U x.swap y.swap) i b z := by
  simp [stressEval,spinEval,map_smulₛₗ,ht]

include h ht in
theorem FieldDagger.both (hk : κ ≠ 0)
    (ha : F.rightHook.StressIdentity U (Complex.I*κ)) : StressPair F U κ := by
  refine ⟨hk,ha,?_⟩
  intro b i z
  have a := congrArg L (ha b i (conj z))
  simp only [map_add,h.polar_pair,h.polar_derivative,map_smulₛₗ,
    stressEval_conj ht,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,neg_mul] at a
  exact a

include h ht in
theorem FieldDagger.tensor {l : ℂ} (hl : l = Complex.I ∨ l = -Complex.I)
    (κ : ℝ) (μ ν ρ : Fin 4) :
    L (cartesian (F.tensor U κ l) μ ν ρ) = cartesian (F.tensor U κ l) μ ν ρ :=
  cartesian_real L _ (F.real_tensor U κ hl L h.derivative h.current ht) μ ν ρ

#print axioms XuGap.FieldDagger.polar_pair
#print axioms XuGap.FieldDagger.polar_derivative
#print axioms XuGap.stressEval_conj
#print axioms XuGap.FieldDagger.both
#print axioms XuGap.FieldDagger.tensor

end XuGap
