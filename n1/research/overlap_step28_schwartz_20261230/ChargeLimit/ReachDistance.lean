import ChargeLimit.DampGain

/-! A periodic integer pseudometric on fine real coordinates, insensitive to orientation and color. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}

lemma reach (x y : Index N) : Near (N*2:ℕ+).val x y := by
  refine ⟨fun a => ((y.1.1 a - x.1.1 a).val : ℤ),fun a => ?_,fun a => ?_⟩
  · have h := ZMod.val_lt (y.1.1 a - x.1.1 a)
    dsimp only
    omega
  · rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    abel

def steps (x y : Index N) :=
  Nat.find (show ∃ n, Near n x y from ⟨_,reach x y⟩)

lemma near (x y : Index N) : Near (steps x y) x y :=
  Nat.find_spec (show ∃ n, Near n x y from ⟨_,reach x y⟩)

lemma steps_le (h : Near n x y) : steps x y ≤ n :=
  Nat.find_min' (show ∃ n, Near n x y from ⟨_,reach x y⟩) h

lemma comm (x y : Index N) : steps x y = steps y x := by
  suffices h : ∀ a b : Index N, steps a b ≤ steps b a from le_antisymm (h _ _) (h _ _)
  intro a b
  obtain ⟨w,hw,e⟩ := near b a
  apply steps_le
  refine ⟨-w,fun a => ?_,fun i => ?_⟩
  · rw [Pi.neg_apply]
    have := hw a
    omega
  · rw [Pi.neg_apply,Int.cast_neg,e]
    abel

lemma triangle (x y z : Index N) : steps x z ≤ steps x y + steps y z :=
  steps_le ((near x y).add (near y z))

@[simp] lemma self (x : Index N) : steps x x = 0 :=
  Nat.eq_zero_of_le_zero (steps_le (Near.refl _ _))

lemma outside (h : n < steps x y) : ¬ Near n x y := fun e => h.not_ge (steps_le e)

end ChargeLimit.LocalResponse
