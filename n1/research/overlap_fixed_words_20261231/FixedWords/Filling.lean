import FixedWords.Capacity

/-! The exponential price of a filled grid, after fixing its word. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

variable {tr : Trajectory} {D : Notes tr}

theorem each_filling (ha : 0 < D.a₀) (h : FieldNodes.ManyFields D) : EachFilling D := by
  intro A k m δ hA hm hδ
  obtain ⟨C, e, r, h⟩ := h A hA
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  let ℓ := 2 * (m : ℝ) * D.a₀
  have hℓ : 0 ≤ ℓ := by unfold ℓ; positivity
  let c := C / ε ^ e
  have a : 1 ≤ Real.exp (|C| * ℓ ^ 4) := Real.one_le_exp_iff.mpr (by positivity)
  have b : 1 ≤ (max 1 |c|) ^ k := one_le_pow₀ (le_max_left _ _)
  refine ⟨Real.exp (|C| * ℓ ^ 4) * (max 1 |c|) ^ k, r, one_le_mul_of_one_le_of_one_le a b, ?_⟩
  filter_upwards [h] with i hi H hs w hw
  have labs : ∀ p ∈ w, p.1 ∈ A := fun p hp => by
    obtain ⟨_, _, ht, _⟩ := hw.mem hp
    exact ht
  have I : Inside tr i ε w := fun p hp x hx μ =>
    (inside hℓ hs subset_rfl hw p hp x hx μ).trans (sub_le_sub_left (min_le_left δ 1) _)
  have W : w.Pairwise (Sep ε) :=
    (Filled.sep hℓ hδ hw).imp fun s x hx y hy => (min_le_left _ _).trans (s x hx y hy)
  filter_upwards [hi ε w hε (min_le_right _ _) labs I W] with N hN
  have vol : tr.side i ^ 4 = ℓ ^ 4 * ((2 * H) ^ 4 : ℕ) := by rw [hs]; unfold ℓ; push_cast; ring
  rw [mul_pow, ← Real.exp_nat_mul]
  refine hN.trans ((mul_le_mul_of_nonneg_left (capacity hw c) (Real.exp_pos _).le).trans ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [vol, mul_comm (((2 * H) ^ 4 : ℕ) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- The plain hypotheses needed to use the chessboard proof. -/
structure Basis (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (D : Notes tr) : Prop where
  grid : Grid D
  conventions : Conventions D
  translation : GridTranslation D
  reflection : ReflectionPositive D
  many : FieldNodes.ManyFields D
  mass : MassComparison R z D

theorem Basis.each {R z} (b : Basis (tr := tr) R z D) : EachFilling D := each_filling b.grid.pos b.many

end FixedWords

#print axioms FixedWords.each_filling
#print axioms FixedWords.Basis.each
