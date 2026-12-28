import TwistGap

/-!
# The vacuum graph has the full plus rank
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix Module Submodule
variable {U : Config n} {D B C W r : ℝ} {d : Band U B}
variable {m : ℕ} {Z : Reading d m}

def flatBase (n : ℕ) : ℝ := ((n:ℝ)*flatPrice)⁻¹

theorem flat_base (n : ℕ) [NeZero n] : 0 < flatBase n ∧ flatBase n ≤ 1 := by
  have s := freeCost_nonneg
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  have b : 1 ≤ (n:ℝ)*flatPrice := one_le_mul_of_one_le_of_one_le a
    (le_add_of_nonneg_right s)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le b),inv_le_one_of_one_le₀ b⟩

def VacuumFloor (d : Band U B) := ∀ u, ‖u‖ ≤ n*flatPrice*‖bandDirac d.F u‖

theorem flat_opposite (a : VacuumFloor d) (v : Fields n) (h : v ∈ (physicalPlus n)ᗮ) :
    flatBase n*‖v‖ ≤ ‖(occupied d.F)ᗮ.orthogonalProjection v‖ := by
  have t := a v
  rw [band_minus d.F _ h] at t
  have p := flatPrice_pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [flatBase,inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)*flatPrice),
    occupied_complement_norm d.F (band_graph d).1]
  exact t

theorem flat_inj (a : VacuumFloor d) :
    Function.Injective (plusRead (physicalPlus n) (occupied d.F)) :=
  read_injective _ _ (flat_base n).1 (flat_base n).2 (flat_opposite a)

theorem flat_no_kernel (a : VacuumFloor d) :
    LinearMap.ker (bandDirac d.F) = ⊥ ∧ missing d.F = ⊥ := by
  have h : LinearMap.ker (bandDirac d.F) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have e := a x
    rw [hx,norm_zero,mul_zero] at e
    exact norm_le_zero_iff.mp e
  exact ⟨h,eq_bot_iff.mpr fun x hx => show x ∈ (⊥ : Submodule ℂ (Fields n)) from
    h ▸ LinearMap.mem_ker.mpr (kills_missing (band_graph d).1 x hx)⟩

theorem flat_rank (a : VacuumFloor d) : finrank ℂ (occupied d.F) = 6*n^4 := by
  have b := (plusRead (physicalPlus n) (occupied d.F)).finrank_range_add_finrank_ker
  have g := finrank_add_inf_finrank_orthogonal (read_into (physicalPlus n) (occupied d.F))
  rw [read_complement,show (occupied d.F)ᗮ ⊓ physicalPlus n = ⊥ from (flat_no_kernel a).2,
    finrank_bot,add_zero,physicalPlus_rank] at g
  rw [LinearMap.ker_eq_bot.mpr (flat_inj a),finrank_bot,add_zero,g] at b
  exact b.symm

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_base
#print axioms XuGap.MagneticGrid.flat_opposite
#print axioms XuGap.MagneticGrid.flat_inj
#print axioms XuGap.MagneticGrid.flat_no_kernel
#print axioms XuGap.MagneticGrid.flat_rank
