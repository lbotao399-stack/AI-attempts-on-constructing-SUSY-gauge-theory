import LoContract

/-!
# One fixed boost forces full Lorentz invariance by shear contraction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory VacuumBalance
namespace LorentzCorner
variable {T : Theory} {v : T.H}

theorem scaled (h : T.U.lor axis v = v) (z : ℂ) :
    ‖T.U.lor (upper (4*z)) v - v‖ = ‖T.U.lor (upper z) v - v‖ ∧
    ‖T.U.lor (lower (4*z)) v - v‖ = ‖T.U.lor (lower z) v - v‖ := by
  have p := congrArg (fun A => T.U.lor A v) (upper_scale z)
  have q := congrArg (fun A => T.U.lor A v) (lower_scale z)
  simp only [map_mul] at p q
  change T.U.lor axis (T.U.lor (upper z) v) = T.U.lor (upper (4*z)) (T.U.lor axis v) at p
  change T.U.lor (lower z) (T.U.lor axis v) = T.U.lor axis (T.U.lor (lower (4*z)) v) at q
  rw [h] at p q
  constructor
  · rw [← (T.U.lor axis).norm_map (T.U.lor (upper z) v - v),map_sub,h,p]
  · rw [← (T.U.lor axis).norm_map (T.U.lor (lower (4*z)) v - v),map_sub,h,← q]

theorem shears (h : T.U.lor axis v = v) (z : ℂ) :
    T.U.lor (upper z) v = v ∧ T.U.lor (lower z) v = v := by
  constructor
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact contract ((((T.U.lor_continuous v).comp upper_cont).sub continuous_const).norm)
      (by simp [upper_zero]) (fun w => (scaled h w).1) z
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact contract ((((T.U.lor_continuous v).comp lower_cont).sub continuous_const).norm)
      (by simp [lower_zero]) (fun w => (scaled h w).2) z

theorem of_shears (g : ∀ z : ℂ, T.U.lor (upper z) v = v ∧ T.U.lor (lower z) v = v)
    (A : SL2) : T.U.lor A v = v := by
  have cell (B : SL2) (b : B.1 1 0 ≠ 0) : T.U.lor B v = v := by
    have f (x y z : ℂ) : T.U.lor (upper x * lower y * upper z) v = v := by
      rw [map_mul,map_mul]
      change T.U.lor (upper x) (T.U.lor (lower y) (T.U.lor (upper z) v)) = v
      rw [(g z).1,(g y).2,(g x).1]
    rw [VacuumBalance.split B b]
    exact f _ _ _
  by_cases p : A.1 1 0 = 0
  · have e := cell (lower 1 * A) (move_chart A p)
    rw [map_mul] at e
    apply (T.U.lor (lower 1)).injective
    exact e.trans (g 1).2.symm
  · exact cell A p

theorem all_lorentz (h : T.U.lor axis v = v) (A : SL2) : T.U.lor A v = v :=
  of_shears (shears h) A

#print axioms LorentzCorner.scaled
#print axioms LorentzCorner.shears
#print axioms LorentzCorner.of_shears
#print axioms LorentzCorner.all_lorentz
end LorentzCorner
