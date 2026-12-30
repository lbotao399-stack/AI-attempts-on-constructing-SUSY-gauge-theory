import Regularity.ClassicalSpace

/-!
# A complex-linear isomorphism between the pointwise and weak kernels
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


theorem classical_iff (ε : ℝ) (v : Vec → Fiber) :
    v ∈ classicalSpace ε ↔ Test v ∧ harmonic ε v := Iff.rfl

def realize (ε : ℝ) : classicalSpace ε →ₗ[ℂ] weakSpace ε where
  toFun v :=
    let h := (classical_iff _ _).mp v.property
    ⟨cellOf h.1,(membership h.1).mpr h.2⟩
  map_add' u v := Subtype.ext (cell_add ((classical_iff _ _).mp u.property).1
    ((classical_iff _ _).mp v.property).1)
  map_smul' c v := Subtype.ext (cell_smul ((classical_iff _ _).mp v.property).1 c)

theorem realize_ae (ε : ℝ) (u : classicalSpace ε) :
    (realize ε u).val =ᵐ[unitMeasure] u.val :=
  cell_eq ((classical_iff _ _).mp u.property).1

theorem realize_injective (ε : ℝ) : Function.Injective (realize ε) := by
  intro v w e
  apply Subtype.ext
  apply ((classical_iff _ _).mp v.property).1.ext ((classical_iff _ _).mp w.property).1
  refine (realize_ae ε v).symm.trans ?_
  rw [e]
  exact realize_ae ε w

theorem realize_surjective (ε : ℝ) : Function.Surjective (realize ε) := by
  intro x
  have h := (hilbert_weak ε x.val).mp x.property
  obtain ⟨u,⟨p,b,q⟩,_⟩ := (weak_regular _ _).mp h
  let v : classicalSpace ε := ⟨u,p,b⟩
  exact ⟨v,Subtype.ext (Lp.ext ((realize_ae ε v).trans q))⟩

def kernelIso (ε : ℝ) : classicalSpace ε ≃ₗ[ℂ] weakSpace ε :=
  LinearEquiv.ofBijective (realize ε) ⟨realize_injective ε,realize_surjective ε⟩

#print axioms XuGap.MagneticGrid.Regularity.classical_iff
#print axioms XuGap.MagneticGrid.Regularity.realize
#print axioms XuGap.MagneticGrid.Regularity.realize_ae
#print axioms XuGap.MagneticGrid.Regularity.realize_injective
#print axioms XuGap.MagneticGrid.Regularity.realize_surjective
#print axioms XuGap.MagneticGrid.Regularity.kernelIso

end XuGap.MagneticGrid.Regularity
