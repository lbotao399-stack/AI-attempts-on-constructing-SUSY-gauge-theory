import NativeBound.Early
import NativeBound.Coordinates

/-! Recover the scale paid by the inverse on each actual derivative jet. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {S : Layer LevelFlow.Field d}

theorem width_cost (h : w.b s ≤ w.b (s+1)) :
    ‖(radius tr w (s+1) / radius tr w s)⁻¹‖ ≤ ratioAt tr s := by
  rw [inv_div,norm_div,width_norm,width_norm,ratioAt,
    div_le_div_iff₀ (mul_pos (pow_pos (Nat.cast_pos.mpr (w.pos _)) _) (tr.a_pos _)) (tr.a_pos _)]
  rw [mul_assoc,mul_left_comm (tr.a s)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _) (mul_nonneg (tr.a_pos _).le (tr.a_pos _).le)

theorem half_eq (tr : Trajectory) (s d : ℕ) :
    (Real.sqrt (ratioAt tr s)) ^ d = ratioAt tr s ^ ((d:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (ratio_pos tr s).le]
  congr 1
  ring

def Local (S : Layer LevelFlow.Field d) (C : ℝ) : Prop :=
  ∃ ε : ℝ, ∃ H : ∀ n, Module.End ℂ (LevelFlow.Field n),
    Five S.tests S.incoming (fun n => (Real.sqrt ‖S.spacing‖ : ℂ) ^ n) H ε d ∧
    Reference H C d ∧ 0 ≤ C ∧ C * (ceiling Unit d * ε) ≤ 1/2

theorem mesh_cost (e : S.spacing = mesh tr s / mesh tr (s+1)) :
    ‖S.spacing‖ = ratioAt tr s := by
  rw [e,norm_div,mesh,mesh,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (tr.a_pos _),abs_of_pos (tr.a_pos _)]
  rfl

end NativeBound

#print axioms NativeBound.width_cost
#print axioms NativeBound.half_eq
#print axioms NativeBound.mesh_cost
