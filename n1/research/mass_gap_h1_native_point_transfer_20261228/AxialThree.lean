import D4Bridge.NativeProjection

/-! The raised three-form of the real axial current. The four metric
factors stay inside the coefficient until the two derivative signs are fixed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (C : MultipletChart Z F)

theorem axis_exchange (i j r s : Fin 4) : Hook.eps i j r s = -Hook.eps r j i s := by
  have h : ![Hook.e i,Hook.e j,Hook.e r,Hook.e s] =
      ![Hook.e r,Hook.e j,Hook.e i,Hook.e s] ∘ Equiv.swap (0:Fin 4) 2 := by
    funext k
    fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).map_swap _
    (show (0:Fin 4) ≠ 2 by decide)

theorem axis_last (i j r s : Fin 4) : Hook.eps i j r s = -Hook.eps i r j s := by
  have h : ![Hook.e i,Hook.e j,Hook.e r,Hook.e s] =
      ![Hook.e i,Hook.e r,Hook.e j,Hook.e s] ∘ Equiv.swap (1:Fin 4) 2 := by
    funext k
    fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).map_swap _
    (show (1:Fin 4) ≠ 2 by decide)

theorem signed_sum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (X : Fin 4 → Y)
    (a b : Fin 4 → ℝ) (h : ∀ i, a i = -b i) :
    (∑ s, a s • X s) = -∑ s, b s • X s := by
  simp only [h,neg_smul,Finset.sum_neg_distrib]

set_option synthInstance.maxHeartbeats 90000
def axialForm (i j m : Fin 4) : Density J.resolution.smooth :=
  ∑ s : Fin 4, ((hookSign i * hookSign j * Hook.eps i j m s * hookSign m * hookSign s) •
    chartDensity C (axialSlot F s) : Density J.resolution.smooth)

theorem axial_exchange (i j m : Fin 4) : axialForm C i j m = -axialForm C m j i := by
  unfold axialForm
  refine signed_sum (fun s => chartDensity C (axialSlot F s)) _ _ fun s => ?_
  rw [axis_exchange]
  ring

theorem axial_last (i j m : Fin 4) : axialForm C i j m = -axialForm C i m j := by
  unfold axialForm
  refine signed_sum (fun s => chartDensity C (axialSlot F s)) _ _ fun s => ?_
  rw [axis_last]
  ring

theorem axial_local (par : testParity C) (i j m : Fin 4) :
    Z.fields.densityLocal (axialForm C i j m) := by
  intro a g hg f hf h
  simp only [axialForm,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Commute.sum_left _ _ _ fun s _ =>
    (chart_local C par (axial_part_even (F:=F) s) a g hg f hf h).smul_left _

#print axioms XuGap.NativeSchwartz.signed_sum
#print axioms XuGap.NativeSchwartz.axis_exchange
#print axioms XuGap.NativeSchwartz.axis_last
#print axioms XuGap.NativeSchwartz.axialForm
#print axioms XuGap.NativeSchwartz.axial_exchange
#print axioms XuGap.NativeSchwartz.axial_last
#print axioms XuGap.NativeSchwartz.axial_local
end XuGap.NativeSchwartz
