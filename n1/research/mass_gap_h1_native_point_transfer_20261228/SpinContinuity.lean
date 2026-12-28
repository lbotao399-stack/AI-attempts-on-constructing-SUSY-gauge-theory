import D4Bridge.MeasuredDifferences

/-! Read two columns at the first point and the inverse image of a
single spinor at the second. Steinhaus gives continuity at the identity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
    {J : JointSpectrum H} {A : LorentzAction J Λ} (B : SpinKinematics A)
    [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

theorem matrix_at_one (u : WeylPair) : ContinuousAt (fun g => B.matrix g u) 1 := by
  let p : Λ → WeylPair × WeylPair × WeylPair := fun a =>
    (B.matrix a (spinUnit 0),B.matrix a (spinUnit 1),B.matrix a⁻¹ u)
  let L : (WeylPair × WeylPair × WeylPair) × (WeylPair × WeylPair × WeylPair) → WeylPair := fun z => z.2.2.2 0 • z.1.1 + z.2.2.2 1 • z.1.2.1
  have hp : Measurable p := (B.rowMeas _).prodMk
    ((B.rowMeas _).prodMk ((B.rowMeas u).comp measurable_inv))
  have hL : Continuous L := by
    unfold L
    fun_prop
  refine measurable_difference hp hL ?_
  intro a b
  dsimp only [L,p]
  rw [div_eq_mul_inv,map_mul,Module.End.mul_apply,← map_smul,← map_smul,
    ← map_add,spinUnit_expansion]

theorem matrix_continuous (u : WeylPair) : Continuous fun g => B.matrix g u := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have h : ContinuousAt (fun a => g⁻¹ * a) g := by fun_prop
  have d : ContinuousAt (fun a => B.matrix a u) (g⁻¹ * g) := by
    rw [inv_mul_cancel]
    exact matrix_at_one B u
  have k := (B.matrix g).continuous_of_finiteDimensional.continuousAt.comp (d.comp h)
  have e : (fun a => B.matrix g (B.matrix (g⁻¹ * a) u)) = fun a => B.matrix a u := by
    funext a
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]
  rw [← e]
  exact k

theorem row_orbit (v : WeylPair × WeylPair) : Continuous fun g => B.row g v :=
  (matrix_continuous B v.1).prodMk ((show Continuous (fun z : WeylPair => conj z) from
    continuous_star).comp (matrix_continuous B (conj v.2)))

#print axioms XuGap.NativeSchwartz.matrix_at_one
#print axioms XuGap.NativeSchwartz.matrix_continuous
#print axioms XuGap.NativeSchwartz.row_orbit
end XuGap.NativeSchwartz
