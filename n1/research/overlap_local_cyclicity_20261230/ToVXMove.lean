import ToVXClaim
import OsEntries

/-! Translate the reflected word back, retaining the physical parity factor. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L : Type} {R : Alphabet L} {M : Motion R}
  {C : ℝ≥0 → Word R → Word R} {h : List L → ℂ}

def scalar (R : Alphabet L) (a : L) (i u : Word R) : ℂ :=
  internal R i.val * OsReflection.phase (count R i.val + (R.rows a % 2 + count R u.val))

theorem move_entry (s : ∀ t w, (C t w).val = translate M (time t) w.val)
    (z : ∀ x w, h (translate M x w) = h w) (a : L) (i u : Word R)
    (τ : ℝ≥0) (t : ℝ) (j : 0 < t) (k : t < (τ : ℝ))
    (W : List L) (r : count R W % 2 = R.rows a % 2) :
    FieldReconstruction.sandwich R h W (C t.toNNReal i) (C ((τ:ℝ)-t).toNNReal u) =
      scalar R a i u * h (reflected R i.val ++
        (translate M (time t) W ++ translate M (time τ) u.val)) := by
  have e := z (time t) (translate M (time (-t)) (reflected R i.val) ++
    (W ++ translate M (time ((τ : ℝ)-t)) u.val))
  have d (p q : List L) : translate M (time t) (p ++ q) =
      translate M (time t) p ++ translate M (time t) q := List.map_append
  rw [d,d,add_shift,add_shift,← time_add,← time_add,add_neg_cancel,time_zero,zero_shift,
    show t + ((τ : ℝ) - t) = τ by ring] at e
  have m : OsReflection.phase (count R i.val + (count R W + count R u.val)) =
      OsReflection.phase (count R i.val + (R.rows a % 2 + count R u.val)) := by
    unfold OsReflection.phase
    congr 1
    omega
  simp only [FieldReconstruction.sandwich,scalar,s,internal_shift,count_shift,flip_later,
    Real.coe_toNNReal _ j.le,Real.coe_toNNReal _ (sub_nonneg.mpr k.le),m,e]

theorem move_probe (s : ∀ t w, (C t w).val = translate M (time t) w.val)
    (z : ∀ x w, h (translate M x w) = h w) (D : Probes T L)
    (V : T.L) (g : SpaceTest) (a : L) (i u : Word R) (τ : ℝ≥0)
    (t : ℝ) (j : 0 < t) (k : t < (τ : ℝ)) (n : ℕ)
    (p : ∀ m, count R (D.letters n V g m) % 2 = R.rows a % 2) :
    wordProbes R h D n V g (C t.toNNReal i) (C ((τ : ℝ)-t).toNNReal u) =
      scalar R a i u * probeValue M h D V g i (translate M (time τ) u.val) t n := by
  unfold wordProbes probeValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [move_entry s z a i u τ t j k _ (p m),mul_left_comm]

#print axioms GapWords.scalar
#print axioms GapWords.move_entry
#print axioms GapWords.move_probe
end GapWords
