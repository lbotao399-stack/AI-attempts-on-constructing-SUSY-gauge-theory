import PatchGap.Square

/-! At the identity configuration every marked visit contributes the signed stored-link indicator. Coincident positive and negative occurrences cancel algebraically. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

omit [NeZero n] in
theorem impulse_entry (z : Coordinate n) (e : Link n) (c : Fin 3) :
    coord c (impulse z e) = spike c z e := by
  rcases z with ⟨f,i⟩
  by_cases h : e = f <;> simp [impulse,h,spike,coord_basis]

omit [NeZero n] in
theorem flat_word (p : List (Link n × Bool)) : word 1 p = 1 := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [word,value,ih,fund_one]

omit [NeZero n] in
theorem flat_step (e : Link n × Bool) (z : Coordinate n) :
    tangent 1 z e = if e.2 then impulse z e.1 else -impulse z e.1 := by
  simp [tangent,fund_one]

theorem flat_curl (p : CurlRead n) (c : Fin 3) (z : Coordinate n) :
    dCurv 1 p c z = face p (spike c z) := by
  simp only [dCurv,loop,linear,flat_word,flat_step,value,Pi.one_apply,fund_one,star_one,
    ite_true,Bool.false_eq_true,ite_false,mul_one,one_mul,map_add,map_neg,map_zero,impulse_entry,
    face,curl]
  ring

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.impulse_entry
#print axioms XuGap.PatchGap.flat_word
#print axioms XuGap.PatchGap.flat_step
#print axioms XuGap.PatchGap.flat_curl
