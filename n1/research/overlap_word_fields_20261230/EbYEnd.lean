import EbYIncrement
import EbYLimit

/-! The sharp-time bound at the slab scales implies the polynomial estimate
on every finite combination, for both input exponents N + 1. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer

theorem sharp : SharpClaim := by
  intro T B I C E s g r A D N d a x y
  have p := (recover g r d a x y N).norm
  apply le_of_tendsto p
  refine Eventually.of_forall fun n => (uniform s g r d a x y n).trans ?_
  have j : 0 ≤ D * weight E (N+1) x * weight E (N+1) y := by unfold weight; positivity
  have z : 3 - 2 * scale n ≤ 3 := by linarith [scale_pos n]
  refine (mul_le_mul_of_nonneg_right z j).trans_eq ?_
  unfold weight
  ring

theorem thermal : ThermalClaim := by
  intro T B I C E K s g r a V
  obtain ⟨N,D,u,d,p⟩ := a V
  refine ⟨N+1,N+1,3 * D * (2^(N+1) : ℝ)^2,u,by positivity,fun f x y => ?_⟩
  refine (sharp B C E s g r _ _ N (mul_nonneg d (apply_nonneg _ _)) (p f) x y).trans_eq ?_
  ring

#print axioms SlabTransfer.sharp
#print axioms SlabTransfer.thermal
end SlabTransfer
