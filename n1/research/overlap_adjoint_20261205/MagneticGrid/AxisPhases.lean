import SeamAngles

/-!
# Exact ordinary and reflected phases on the four axes
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 455000
set_option maxRecDepth 4000

open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open scoped ComplexConjugate
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem phase_first (x : Site n) : phaseTwice (seamAngle x 0) =
    phaseEdge 1 (ZMod.finEquiv n x.1) (ZMod.finEquiv n x.2.1) := by
  rw [angle_first,phaseEdge,jump,fin_val]
  split
  · rw [one_mul,char_value,fin_val,phaseTwice]
    push_cast
    congr 1
    ring
  · simp [phaseTwice,AddChar.map_zero_eq_one]

theorem phase_second (x : Site n) : phaseTwice (seamAngle x 1) =
    star (rowPhase n (ZMod.finEquiv n x.1)) := by
  rw [angle_second,phaseTwice,rowPhase,fin_val,char_natural]
  change Complex.exp _ = conj (Complex.exp _)
  rw [←Complex.exp_conj]
  push_cast
  simp only [map_div₀,map_mul,map_natCast,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
  congr 1
  ring

theorem phase_third (x : Site n) : phaseTwice (seamAngle x 2) =
    phaseEdge (-2) (ZMod.finEquiv n x.2.2.1) (ZMod.finEquiv n x.2.2.2) := by
  rw [angle_third,phaseEdge,jump,fin_val]
  split
  · rw [neg_mul (2:ZMod n),←stdChar_star,two_mul (ZMod.finEquiv n x.2.2.2),←ZMod.natCast_zmod_val (ZMod.finEquiv n x.2.2.2),
      ←Nat.cast_add,fin_val,char_natural,phaseTwice]
    change Complex.exp _ = conj (Complex.exp _)
    rw [←Complex.exp_conj]
    push_cast
    simp only [map_div₀,map_mul,map_add,map_natCast,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
    congr 1
    ring
  · simp [phaseTwice,AddChar.map_zero_eq_one]

theorem phase_fourth (x : Site n) (g : n=2*t) : phaseTwice (seamAngle x 3) =
    rowPhase t (ZMod.finEquiv n x.2.2.1) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht : (t:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
  have e : (n:ℂ) = 2*(t:ℂ) := by exact_mod_cast g
  rw [angle_fourth,phaseTwice,rowPhase,fin_val,char_natural]
  push_cast
  congr 1
  field_simp
  rw [e]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.phase_first
#print axioms XuGap.MagneticGrid.phase_second
#print axioms XuGap.MagneticGrid.phase_third
#print axioms XuGap.MagneticGrid.phase_fourth
