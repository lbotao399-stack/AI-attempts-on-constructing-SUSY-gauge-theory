import ChargeConservation
import SpinAnti

/-!
# Dotted descent of the axial trace
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

open CurrentBalance

theorem bar_kill (s : Seed T) (d : SpinData T) (a : Fin 2) : T.δb a T.Fb = 0 := by
  have z (i : Fin 2) (V : T.L) : T.δb i (T.δb i V) = 0 := by
    have y := anti_right s d i i V
    rw [← two_smul ℂ] at y
    exact (smul_eq_zero.mp y).resolve_left (by norm_num)
  unfold Fb lamb
  rw [map_smul]
  fin_cases a
  · exact (congrArg (fun y : T.L => (-2 : ℂ) • y) (z 0 (T.δb 1 T.φb))).trans (smul_zero _)
  · have r := anti_right s d 1 0 (T.δb 1 T.φb)
    rw [z, map_zero, add_zero] at r
    exact (congrArg (fun y : T.L => (-2 : ℂ) • y) r).trans (smul_zero _)

def mirror (T : Theory) (a : Fin 2) := T.dd 0 a (T.lam 1) - T.dd 1 a (T.lam 0)

theorem upper (s : Seed T) (d : Data T) (a : Fin 2) :
    T.δb a T.F = (2 * (T.a : ℂ)) • mirror T a := by
  have v := mixed s d 0 a (T.lam 1)
  have low := mixed s d 1 a T.φ
  rw [(d.chiral a).1, map_zero, zero_add] at low
  change T.δb a (T.lam 1) = _ at low
  rw [low, map_smul, (dd_derivation s _ _ _ _).1] at v
  unfold F
  rw [map_smul, eq_sub_of_add_eq' v, ← smul_sub, smul_smul]
  rfl

theorem axial_bar (s : Seed T) (d : Data T) (u : SpinData T) (a : Fin 2) :
    T.δb a T.divR = (-(2 * T.rb / 3)) • mirror T a := by
  have k := congrArg (T.δb a) (axial_trace s d)
  rw [map_smul, map_sub, map_smul, map_smul, bar_kill s u, smul_zero, zero_sub, upper s d a] at k
  have nz : 3 * (T.a : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr s.a_pos.ne')
  apply (smul_right_injective _ nz)
  dsimp only
  rw [k, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

#print axioms TraceBalance.bar_kill
#print axioms TraceBalance.mirror
#print axioms TraceBalance.upper
#print axioms TraceBalance.axial_bar
end TraceBalance
