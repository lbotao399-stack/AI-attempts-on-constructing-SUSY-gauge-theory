import ChargePower
import SpinCoefficients
import LocalBounds.CompactFields

/-!
# Symmetric and alternating parts of one dotted pair

For each undotted index the null fields determine three symmetric
coefficients. The difference of the two off-diagonal entries is fixed
by the scalar relation, with the vacuum constant annihilated.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose UniformGradient Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)
local notation "EndD" => Module.End ℂ D
local notation "Smears" => hookTests.compact → EndD
variable {Λ : Type*} {P : PointFamily m Λ} {a : Λ} {g : Generators m}
    {φ : Grading s} {p : ℝ} {v : ℂ} {z : Z}

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {q : Charges g φ} {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}

def rows (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (z : Z) (i : Fin 2) (y : Z) : Smears :=
  fun f => rowField (M.fz (encode f)) z i y

def rowCoefficients (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) :
    Fin 3 → Fin 2 → Smears :=
  ![fun i => rows M encode UniformGradient.north i UniformGradient.north,
    fun i => rows M encode UniformGradient.north i UniformGradient.south + rows M encode UniformGradient.south i UniformGradient.north,
    fun i => rows M encode UniformGradient.south i UniformGradient.south]

omit [CompleteSpace H] in
theorem read_rows {S : Superalgebra D} (F : FZ S) (z : ℂ) :
    ∀ i, rowField F (1,z) i (1,z) =
      rowField F UniformGradient.north i UniformGradient.north + z • (rowField F UniformGradient.north i UniformGradient.south + rowField F UniformGradient.south i UniformGradient.north) +
      z^2 • rowField F UniformGradient.south i UniformGradient.south := by
  intro i
  simp only [rowField,UniformGradient.north,UniformGradient.south,spinVariation,spinCurrent,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,one_smul,zero_smul,zero_add,add_zero,map_zero]
  module

theorem null_evaluation (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (z : ℂ) : spinValue (rowCoefficients M encode) (extremal 3 2 z) =
      (fun f : hookTests.compact => nullField (M.fz (encode f)) (1,z)) := by
  funext f
  simp [spinValue,extremal,Fin.sum_univ_succ,rowCoefficients,nullField,read_rows,rows]
  module

#print axioms XuGap.EnergyUnits.read_rows
#print axioms XuGap.EnergyUnits.null_evaluation
end EnergyUnits
end XuGap
