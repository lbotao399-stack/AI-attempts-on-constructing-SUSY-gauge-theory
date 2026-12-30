import OddSlope

/-!
# A constant graded defect on each spacelike translation segment
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance GoT.Deriv Set
open scoped GoT.LineDeriv

theorem flat_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 r) : F 1 = F 0 := by
  have q : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun r hr => (h r hr).differentiableAt.differentiableWithinAt) ?_
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  intro r hr
  rw [fderivWithin_eq_fderiv (q r hr) (h r hr).differentiableAt, (h r hr).hasFDerivAt.fderiv]
  ext
  simp

theorem defect_slope (s : Seed T) (d : Data T) (V W : T.L) (f g : Test)
    (p : T.par V = -V) (q : T.par W = -W) (v w : T.U.smooth) (e : E4)
    (t : ℝ) (h : Spacelike f (tr (t • e) g)) :
    HasDerivAt (fun r : ℝ =>
      ⟪(T.field (T.star V) (Deriv.cj f) w : T.H), (T.field W (tr (r • e) g) v : T.H)⟫_ℂ +
      ⟪(w : T.H), (T.field W (tr (r • e) g) (T.field V f v) : T.H)⟫_ℂ) 0 t := by
  have a := (hasDerivAt_const t (T.field (T.star V) (Deriv.cj f) w : T.H)).inner ℂ
    (slope d W g v e t)
  have b := (hasDerivAt_const t (w : T.H)).inner ℂ (slope d W g (T.field V f v) e t)
  have z := congrArg (fun m : Module.End ℂ T.U.smooth => ⟪(w : T.H), (m v : T.H)⟫_ℂ)
    (odd_line s d V W f _ h p q e)
  simp only [LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_right,
    LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right] at z
  rw [d.field_star V f _ (Deriv.cj_apply f)] at z
  simpa only [inner_zero_left, zero_add, add_zero, inner_neg_right, ← neg_add, z, neg_zero]
    using a.add b

#print axioms OddLocal.flat_interval
#print axioms OddLocal.defect_slope
end OddLocal
