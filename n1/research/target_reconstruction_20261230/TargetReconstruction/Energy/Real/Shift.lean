import TargetReconstruction.Energy.Real.Data
import TargetReconstruction.Energy.Slope.Shift

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Shift.lean` (#2558, Guo Shaoyang).

 The shift uses only real secants on the closed interval. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

theorem real_right_sub (h : RealData X) : right X ⊆ Icc X.lo X.hi :=
  Icc_subset_Icc (by linarith [h.space,h.C₁]) le_rfl

theorem real_slopes_le (h : RealData X) {c D : ℝ} {f : ℝ → ℝ}
    (rate : ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c*(y-x) ≤ f y - f x ∧ f y - f x ≤ D*(y-x)) : c ≤ D := by
  have a := real_ordered h
  have r := rate X.lo (left_mem_Icc.mpr a.le) X.hi (right_mem_Icc.mpr a.le) a.le
  exact le_of_mul_le_mul_right (r.1.trans r.2) (sub_pos.mpr a)

/-- The coupling at one end of the shift as a function of the coupling at the other end. `f` and `g` are the two readings of the bare coupling, which may belong to two schedules. -/
theorem real_beta_shift (h : RealData X) {c D : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (rf : ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c*(y-x) ≤ f y - f x ∧ f y - f x ≤ D*(y-x))
    (rg : ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c*(y-x) ≤ g y - g x ∧ g y - g x ≤ D*(y-x))
    (s : ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, f δ = g δ') :
    ∃ ξ, Stretch X.lo X.hi (c/D) (X.hi-X.C₁) X.hi ξ ∧ ∀ x ∈ right X, ξ x ≤ x ∧ f x = g (ξ x) := by
  have cd := real_slopes_le h rf
  have hd := hc.trans_le cd
  have j : ∀ x ∈ right X, ∃ y ∈ Icc (x-X.C₁) x, f x = g y :=
    fun x hx => s x ⟨by linarith [hx.1,h.space,h.C₁],hx.2⟩
  choose! ξ mem eq using j
  have sub : MapsTo ξ (right X) (Icc X.lo X.hi) := fun x hx =>
    ⟨by linarith [(mem x hx).1,hx.1,h.space,h.C₁], (mem x hx).2.trans hx.2⟩
  have t (x) (hx : x ∈ right X) (y) (hy : y ∈ right X) (xy : x ≤ y) :
      0 ≤ ξ y - ξ x ∧ (c/D)*(y-x) ≤ ξ y - ξ x ∧ ξ y - ξ x ≤ (D/c)*(y-x) := by
    obtain ⟨l,r⟩ := rf x (real_right_sub h hx) y (real_right_sub h hy) xy
    rw [eq x hx,eq y hy] at l r
    have le : ξ x ≤ ξ y := by
      by_contra! u
      have a := (rg _ (sub hy) _ (sub hx) u.le).1
      linarith [mul_pos hc (sub_pos.mpr u), mul_nonneg hc.le (sub_nonneg.mpr xy)]
    obtain ⟨v,z⟩ := rg _ (sub hx) _ (sub hy) le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd, le_div_iff₀ hc]
    exact ⟨sub_nonneg.mpr le, by linarith, by linarith⟩
  refine ⟨ξ, ⟨sub, ?_, fun x hx y hy le => (t x hx y hy le).2.1⟩,
    fun x hx => ⟨(mem x hx).2,eq x hx⟩⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (D/c)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with s | s
  · obtain ⟨a,_,b⟩ := t x hx y hy s
    rw [abs_sub_comm, abs_of_nonneg a, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr s)]
    exact b
  · obtain ⟨a,_,b⟩ := t y hy x hx s
    rw [abs_of_nonneg a, abs_of_nonneg (sub_nonneg.mpr s)]
    exact b

end RealSlopes
