import LocalBounds.StressCartesian
/-! The Minkowski divergence vanishes on the same compact tests as the
primary measurements. The two minus signs are from integration by parts. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)

open Continuum (Sector Motion Fields Currents Ops hookTests)
variable [CompleteSpace H] {Λ : Type*} {s : Sector D} {m : Motion s}
    {φ : Fields m hookTests Λ} {C : Currents φ} {encode : Hook.S → τ} {κ : ℝ}
    {M}

private def fieldAct (D : Submodule ℂ H) : Ops D →ₗ[ℝ] Module.End ℂ D where
  toFun := Continuum.Ops.act
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Compose.stress_conserved
    (raw : PhysicalHook.Primaries M C encode (measuredTensor M κ)) :
    Hook.Conserved C.T := by
  intro j f hf
  have hx := congrArg (PhysicalHook.test M (encode f)) (stress_cartesian M κ j)
  rw [map_sum,map_zero] at hx
  have h (i : Fin 4) : fieldAct D (C.T j i (Hook.U i f)) =
      -PhysicalHook.test M (encode f) ((Hook.sg i : ℂ) •
        D1.partialField M i (D1.cart2 (measuredTensor M κ) j i)) := by
    have deriv : Hook.D i f ∈ Hook.compactTests :=
      hookTests.deriv_mem i (show f ∈ hookTests.compact from hf)
    rw [show Hook.U i f = Hook.sg i • Hook.D i f from rfl,map_smul,map_smul,map_smul]
    change Hook.sg i • (C.T j i (Hook.D i f)).act =
      -((Hook.sg i : ℂ) • D1.tested M (encode f)
        (D1.partialField M i (D1.cart2 (measuredTensor M κ) j i)))
    rw [raw.derivative _ hf,raw.stress _ deriv,smul_neg,neg_neg,Cartesian.real_scale]
  apply Subtype.ext
  change fieldAct D (∑ i, C.T j i (Hook.U i f)) = 0
  rw [map_sum]
  simp_rw [h]
  rw [Finset.sum_neg_distrib,hx,neg_zero]

#print axioms XuGap.Compose.stress_conserved
end XuGap
