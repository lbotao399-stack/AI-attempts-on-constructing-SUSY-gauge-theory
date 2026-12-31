import ChargeLimit.MinorReplacement
import ChargeLimit.CutoffParity

/-! An explicit matrix for every ordered word. Repeats and odd final
length give the zero matrix. No choice of a complementary ordering
or orientation of a minor is needed. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator
open ChargeLimit.Finite

def fill : List n → Matrix n n ℂ → Matrix n n ℂ
  | [], A => A
  | [_], _ => 0
  | p::q::l, A => if p ∈ q::l then 0 else fill l (replacePair p q A)

lemma fill_alt (l : List n) {A : Matrix n n ℂ} (ha : Aᵀ = -A) :
    (fill l A)ᵀ = -fill l A := by
  induction l using List.twoStepInduction generalizing A with
  | nil => exact ha
  | singleton => simp [fill]
  | cons_cons p q l ih _ =>
    rw [fill]
    split
    · simp
    exact ih (replace_alt ha p q)

lemma fill_bound (l : List n) {A : Matrix n n ℂ} (h : ‖A‖ ≤ 1) : ‖fill l A‖ ≤ 1 := by
  induction l using List.twoStepInduction generalizing A with
  | nil => exact h
  | singleton => simp [fill]
  | cons_cons p q l ih _ =>
    rw [fill]
    split
    · simp
    next hp => exact ih (replace_bound (fun he => hp (List.mem_cons.mpr (.inl he))) h)

lemma empty_vacuum (N : ℕ+) : berezin (gaussian (0 : FieldOp N)) = 0 := by
  have he := determinant (A:=(0 : FieldOp N)) (by simp)
  rw [Matrix.det_zero,zero_div] at he
  exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp he)).resolve_right mass_ne

lemma single_vanish (A : FieldOp N) (p : Component N) :
    berezin (gaussian A * word [p]) = 0 := by
  rw [word_single]
  change berezin (gaussian A * gluino p) = 0
  have h := flip_berezin (gaussian A * gluino p)
  rw [map_mul,flip_gaussian,flip_gluino,mul_neg,map_neg] at h
  linear_combination (-1/2:ℂ) * h

theorem fill_exact (l : List (Component N)) (A : FieldOp N) :
    berezin (gaussian A * word l) = berezin (gaussian (fill l A)) := by
  induction l using List.twoStepInduction generalizing A with
  | nil => simp [word,fill]
  | singleton p => rw [fill,empty_vacuum,single_vanish]
  | cons_cons p q l ih _ =>
    rw [fill]
    split
    next hp =>
      rw [word_repeat (fun h => (List.nodup_cons.mp h).1 hp),mul_zero,map_zero,empty_vacuum]
    next hp =>
      exact (insert A p q (fun h => hp (List.mem_cons.mpr (.inr h)))).trans (ih _)

end ChargeLimit.Minor
