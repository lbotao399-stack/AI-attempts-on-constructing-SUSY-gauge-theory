import EdgeError
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The closed spin group in the real space of complex matrix entries -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

set_option maxHeartbeats 400000
open Metric Compose Matrix UniformGradient
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

abbrev SpinGrid := Fin 2 → Fin 2 → ℂ

def spinGrid (g : SL2) : SpinGrid := g.val

theorem spinGrid_cont : Continuous spinGrid := spinMatrix

theorem spinGrid_precompact {s : Set SpinGrid} (h : IsCompact s) :
    IsCompact (spinGrid ⁻¹' s) := by
  have c : IsClosed {A : Mat2 | A.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
  exact (IsClosedEmbedding.subtypeVal c).isCompact_preimage (show IsCompact (s : Set Mat2) from h)

theorem spinGrid_nhds {s : Set SL2} (h : s ∈ 𝓝 (1:SL2)) :
    ∃ V ∈ 𝓝 (spinGrid 1), spinGrid ⁻¹' V ⊆ s := by
  change s ∈ @nhds SL2 (TopologicalSpace.induced spinGrid inferInstance) 1 at h
  rw [nhds_induced] at h
  exact Filter.mem_comap.mp h

def spinGridMul : SpinGrid →L[ℝ] SpinGrid →L[ℝ] SpinGrid :=
  LinearMap.toContinuousLinearMap
   { toFun := fun A => LinearMap.toContinuousLinearMap
       { toFun := fun B => @HMul.hMul Mat2 Mat2 Mat2 _ A B
         map_add' := fun B C => Matrix.mul_add (A : Mat2) (B : Mat2) (C : Mat2)
         map_smul' := fun c B => Matrix.mul_smul (A : Mat2) c (B : Mat2) }
     map_add' := by
       intro A B
       apply ContinuousLinearMap.ext
       exact fun C => Matrix.add_mul (A : Mat2) (B : Mat2) (C : Mat2)
     map_smul' := by
       intro c A
       apply ContinuousLinearMap.ext
       exact fun B => Matrix.smul_mul c (A : Mat2) (B : Mat2) }

theorem spinGrid_mul (g h : SL2) :
    spinGrid (g*h) = spinGridMul (spinGrid g) (spinGrid h) := rfl

theorem spinGrid_one (A : SpinGrid) : spinGridMul (spinGrid 1) A = A :=
  Matrix.one_mul (A : Mat2)

#print axioms XuGap.EnergyUnits.spinGrid_cont
#print axioms XuGap.EnergyUnits.spinGrid_precompact
#print axioms XuGap.EnergyUnits.spinGrid_nhds
#print axioms XuGap.EnergyUnits.spinGrid_mul
#print axioms XuGap.EnergyUnits.spinGrid_one

end EnergyUnits
end XuGap
