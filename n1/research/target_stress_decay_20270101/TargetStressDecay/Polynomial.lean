import TargetStressDecay.Slice

/-! The point form pays for the high-band growth. Take heat time (1+E)⁻¹ before using its norm estimate. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H

theorem unheated (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {E s : ℝ} (p : 0 < s) (q : 0 < E) :
    slice U F E = back U s E p * F s * back U s E p :=
  ((coherent U sp g h) E E q le_rfl).symm.trans (subwindow U sp g h p q le_rfl)

theorem grow (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {C : ℝ} {k : ℕ}
    (b : ∀ s, 0 < s → s ≤ 1 → ‖F s‖ ≤ C / s^k) (E : ℝ) (q : 0 < E) :
    ‖slice U F E‖ ≤ (Real.exp 1)^2 * C * (1+E)^k := by
  let s := 1/(1+E)
  have p : 0 < s := by unfold s;positivity
  have t : s ≤ 1 := div_le_self zero_le_one (by linarith)
  have v : s * (E+1) = 1 := by unfold s; field_simp; ring
  have w : ‖back U s E p‖ ≤ Real.exp 1 := (back_norm U sp p q).trans_eq (congrArg Real.exp v)
  have z : ‖F s‖ ≤ C * (1+E)^k := (b s p t).trans_eq
    (by simp [s,div_eq_mul_inv])
  rw [unheated U sp g h p q]
  have y := (norm_mul_le _ _).trans
    (mul_le_mul w z (norm_nonneg _) (Real.exp_pos _).le)
  exact ((norm_mul_le _ _).trans (mul_le_mul y w (norm_nonneg _)
    ((norm_nonneg _).trans y))).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem family_growth (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i)) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ E, 0 < E →
      height (fun i => slice U (F i)) E ≤ C * (1+E)^(5+k) := by
  choose n D b using fun i => (h i).bound
  let m := Finset.univ.sup n
  let C := ∑ i, |D i|
  refine ⟨m-5, Real.exp 1 ^ 2 * C,by unfold C; positivity, fun E p => height_le fun i => ?_⟩
  have w := Finset.le_sup (f := n) (Finset.mem_univ i)
  have v : n i ≤ 5+(m-5) := by unfold m;omega
  have z : D i ≤ C := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have u : 0 ≤ C := by unfold C;positivity
  exact (grow U sp g (h i) (b i) _ p).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left z (sq_nonneg _))
    (pow_le_pow_right₀ (by linarith) v) (by positivity) (by positivity))

end
end TargetStressDecay

#print axioms TargetStressDecay.unheated
#print axioms TargetStressDecay.grow
#print axioms TargetStressDecay.family_growth
