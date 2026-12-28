import SymmetricRows

/-!
# Recovering the offset from the null and scalar fields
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
    {q : Charges g P.grade} {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}

theorem row_difference (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (h : scalarTest (F := P) M encode v ∈ smearPowers s 2) (i : Fin 2) :
    rows M encode UniformGradient.north i UniformGradient.south - rows M encode UniformGradient.south i UniformGradient.north ∈
      smearPowers s (5/2) := by
  have hq := q_power q h i false
  rw [show (2:ℝ) + 1/2 = 5/2 by norm_num] at hq
  have eq : rows M encode UniformGradient.north i UniformGradient.south - rows M encode UniformGradient.south i UniformGradient.north =
      (1/2:ℂ) • (fun f => q.physical.undotted i false (scalarTest (F := P) M encode v f)) := by
    funext f
    have hd : det UniformGradient.north UniformGradient.south = 1 := by simp [det,UniformGradient.north,UniformGradient.south]
    rw [Pi.sub_apply,Pi.smul_apply,rows,rows,frame_minus _ hd,rowField,add_sub_cancel_right]
    simp only [scalarTest,map_sub,map_smul,Superalgebra.undotted,rotatedAction_one,smul_zero,sub_zero]
  rw [eq]
  exact (smearPowers s _).smul_mem _ hq

theorem all_rows (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (h : scalarTest (F := P) M encode v ∈ smearPowers s 2)
    (hn : ∀ c : ℂ, (fun f : hookTests.compact => nullField (M.fz (encode f)) (1,c)) ∈
      smearPowers s (5/2)) (x : Z) (i : Fin 2) (y : Z) :
    rows M encode x i y ∈ smearPowers s (5/2) := by
  let A := smearPowers s (5/2)
  have hs := spin_member A (rowCoefficients M encode) isOpen_univ univ_nonempty
    (fun c _ => by rw [null_evaluation]; exact hn c)
  have h₀ : rows M encode UniformGradient.north i UniformGradient.north ∈ A := hs 0 i
  have h₁ : rows M encode UniformGradient.north i UniformGradient.south + rows M encode UniformGradient.south i UniformGradient.north ∈ A := hs 1 i
  have h₂ : rows M encode UniformGradient.south i UniformGradient.south ∈ A := hs 2 i
  have hd := row_difference M encode h i
  have h₃ : rows M encode UniformGradient.north i UniformGradient.south ∈ A := by
    convert A.smul_mem (1/2:ℂ) (A.add_mem h₁ hd) using 1
    module
  have h₄ : rows M encode UniformGradient.south i UniformGradient.north ∈ A := by
    simpa only [add_sub_cancel_left] using A.sub_mem h₁ h₃
  have eq : rows M encode x i y =
      x.1 • (y.1 • rows M encode UniformGradient.north i UniformGradient.north + y.2 • rows M encode UniformGradient.north i UniformGradient.south) +
      x.2 • (y.1 • rows M encode UniformGradient.south i UniformGradient.north + y.2 • rows M encode UniformGradient.south i UniformGradient.south) := by
    funext f
    simp only [rows,Pi.add_apply,Pi.smul_apply,rowField,UniformGradient.north,UniformGradient.south,spinVariation,spinCurrent,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,one_smul,zero_smul,
      zero_add,add_zero,map_zero]
    module
  rw [eq]
  exact A.add_mem (A.smul_mem _ (A.add_mem (A.smul_mem _ h₀) (A.smul_mem _ h₃)))
    (A.smul_mem _ (A.add_mem (A.smul_mem _ h₄) (A.smul_mem _ h₂)))

theorem offset_power (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ)
    (h : scalarTest (F := P) M encode v ∈ smearPowers s 2)
    (hn : ∀ c : ℂ, (fun f : hookTests.compact => nullField (M.fz (encode f)) (1,c)) ∈
      smearPowers s (5/2)) (w : Momentum) (x : Z) :
    offsetTest (F := P) M encode w x ∈ smearPowers s (5/2) :=
  (smearPowers s (5/2)).add_mem (all_rows M encode h hn x 0 (firstRow (coordinates w)))
    (all_rows M encode h hn x 1 (secondRow (coordinates w)))

#print axioms XuGap.EnergyUnits.row_difference
#print axioms XuGap.EnergyUnits.all_rows
#print axioms XuGap.EnergyUnits.offset_power
end EnergyUnits
end XuGap
