import D4Bridge.ProjectionRead

/-! The partial derivatives of the fixed Pauli system agree with the
derivatives acting on the physical chart. -/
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

theorem partial_chart (v : V) (i : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    chartMap C f hf (D1.partialField F i v) = -chartDensity C v (hookD i f) := by
  rw [D1.partial_apply]
  exact chart_by_parts C v i f hf

theorem raw_chart (κ : ℝ) (i j k : Fin 4) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    chartDensity C (D1.cart3 (D1.raw F true κ (fzStress F κ)) i j k) f =
      -chartDensity C (readTwo (fzStress F κ) j k) (hookD i f) -
      D1.coeff true κ • chartDensity C (DualTensor.volume (DualTensor.raised F) i j)
        (hookD k f) := by
  rw [← chart_apply C _ f hf,DualTensor.raw_cart,map_add,map_smul,partial_chart,
    partial_chart,D1.sign,if_pos rfl,Complex.ofReal_one,one_smul,smul_neg,← sub_eq_add_neg,
    Cartesian.real_scale]
  rfl

#print axioms XuGap.NativeSchwartz.partial_chart
#print axioms XuGap.NativeSchwartz.raw_chart
end XuGap.NativeSchwartz
