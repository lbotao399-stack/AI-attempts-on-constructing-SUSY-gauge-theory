import TargetReconstruction.Energy.Slope.Unit
import TargetReconstruction.Energy.Slope.Tail

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Shift.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The coupling shift is uniformly bi-Lipschitz on the fixed right
interval. It is used once at each lattice, with no composition of shifts. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

def right (X : Model) := Icc (X.hi-X.C₁) X.hi

theorem right_sub (h : Facts X) : right X ⊆ Icc X.lo X.hi :=
  Icc_subset_Icc (by linarith [h.space,h.C₁]) le_rfl

theorem beta_shift (h : Facts X) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ ∀ i N : ℕ, ∃ ξ,
      Stretch X.lo X.hi k (X.hi-X.C₁) X.hi ξ ∧ ∀ x ∈ right X, ξ x ≤ x ∧
      (X.b (i+X.k) N x).re = (X.b i (N+X.K) (ξ x)).re := by
  obtain ⟨c,hc,D,rate⟩ := h.rate
  have cd : c ≤ D := by
    have a := ordered h
    exact le_of_mul_le_mul_right ((rate 0 0 X.lo (left_mem_Icc.mpr a.le)
      X.hi (right_mem_Icc.mpr a.le) a.le).1.trans
      (rate 0 0 X.lo (left_mem_Icc.mpr a.le) X.hi (right_mem_Icc.mpr a.le) a.le).2)
      (sub_pos.mpr a)
  have hd := hc.trans_le cd
  refine ⟨c/D, by positivity, (div_le_one hd).mpr cd, fun i N => ?_⟩
  have j : ∀ x ∈ right X, ∃ y ∈ Icc (x-X.C₁) x, (X.b (i+X.k) N x).re =
      (X.b i (N+X.K) y).re :=
    fun x hx => h.shift i N x ⟨by linarith [hx.1,h.space,h.C₁],hx.2⟩
  choose! ξ mem eq using j
  have sub : MapsTo ξ (right X) (Icc X.lo X.hi) := fun x hx =>
    ⟨by linarith [(mem x hx).1,hx.1,h.space,h.C₁], (mem x hx).2.trans hx.2⟩
  have t (x) (hx : x ∈ right X) (y) (hy : y ∈ right X) (xy : x ≤ y) :
      0 ≤ ξ y - ξ x ∧ (c/D)*(y-x) ≤ ξ y - ξ x ∧ ξ y - ξ x ≤ (D/c)*(y-x) := by
    obtain ⟨l,r⟩ := rate (i+X.k) N x (right_sub h hx) y (right_sub h hy) xy
    rw [eq x hx,eq y hy] at l r
    have le : ξ x ≤ ξ y := by
      by_contra! u
      have a := (rate i (N+X.K) _ (sub hy) _ (sub hx) u.le).1
      linarith [mul_pos hc (sub_pos.mpr u), mul_nonneg hc.le (sub_nonneg.mpr xy)]
    obtain ⟨v,z⟩ := rate i (N+X.K) _ (sub hx) _ (sub hy) le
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

end SlopeSelection
