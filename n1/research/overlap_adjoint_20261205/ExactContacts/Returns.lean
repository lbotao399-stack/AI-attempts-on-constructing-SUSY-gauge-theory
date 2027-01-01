import ExactContacts.Geometry
import XuGap.ActualU2SpinReality

/-!
# Exact return factors

Combining the two legs first reduces every contact to a single ordered
path. The reversal and its sign are part of the identity. For length two
the only returns are a shift followed by its inverse. Both the link and
the antiperiodic seam cancel by the U01 unitarity theorems.
-/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
  XuGap.ActualU2SpinReality

namespace ExactContacts
variable {n : ℕ} [NeZero n]

theorem spin_append (U : Config n) (ds es : List (Fin 4)) :
    spinDiffs U (ds ++ es) = spinDiffs U ds * spinDiffs U es := by
  induction ds with
  | nil => exact (one_mul _).symm
  | cons μ ds ih =>
    change wilsonDiff U μ * spinDiffs U (ds ++ es) =
      wilsonDiff U μ * spinDiffs U ds * spinDiffs U es
    rw [ih, mul_assoc]

theorem spin_transpose (U : Config n) (ds : List (Fin 4)) :
    (spinDiffs U ds)ᵀ = (-1 : ℂ) ^ ds.length • spinDiffs U ds.reverse := by
  induction ds with
  | nil => simp [spinDiffs]
  | cons μ ds ih =>
    change (wilsonDiff U μ * spinDiffs U ds)ᵀ = _
    rw [Matrix.transpose_mul, ih, diff_transpose, List.reverse_cons, spin_append,
      List.length_cons, pow_succ, mul_smul, neg_one_smul, smul_mul_assoc, mul_neg]
    simp [spinDiffs]

theorem charge_spin (U : Config n) (ds : List (Fin 4)) :
    charge * spinDiffs U ds = spinDiffs U ds * charge := by
  induction ds with
  | nil => simp [spinDiffs]
  | cons μ ds ih =>
    change charge * (wilsonDiff U μ * spinDiffs U ds) =
      wilsonDiff U μ * spinDiffs U ds * charge
    rw [← mul_assoc, show charge * wilsonDiff U μ = wilsonDiff U μ * charge from
      liftSpin_diff_commute chargeSpin U μ, mul_assoc, ih, mul_assoc]

theorem kernel_path (U : Config n) (ds es : List (Fin 4)) :
    kernel U ds es = (-1 : ℂ) ^ es.length •
      (spinDiffs U (ds ++ es.reverse) * charge) := by
  rw [kernel, spin_transpose, mul_smul_comm, mul_assoc, charge_spin, spin_append, mul_assoc]

private theorem forward_zero (hn : 4 ≤ n) (U : Config n) (μ ν : Fin 4)
    {i j : Slot n} (h : i.1 = j.1) : (shift U μ * shift U ν) i j = 0 := by
  by_contra e
  obtain ⟨k, a, b⟩ := through e
  exact two_forward hn i.1 μ ν (by rw [← shift_support a, ← shift_support b, h])

private theorem across_zero (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    {i j : Slot n} (h : i.1 = j.1) : (shift U μ * star (shift U ν)) i j = 0 := by
  by_contra e
  obtain ⟨k, a, b⟩ := through e
  exact d (advance_inj_dir hn i.1 (by rw [← shift_support a, h, ← star_shift_support b]))

private theorem reverse_across_zero (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    {i j : Slot n} (h : i.1 = j.1) : (star (shift U μ) * shift U ν) i j = 0 := by
  by_contra e
  obtain ⟨k, a, b⟩ := through e
  exact d (advance_inj_dir hn k.1 (by rw [← star_shift_support a, ← shift_support b, h]))

theorem double_step (hn : 4 ≤ n) (U : Config n) (μ ν : Fin 4)
    {i j : Slot n} (h : i.1 = j.1) :
    (wilsonDiff U μ * wilsonDiff U ν) i j =
      (if μ = ν then -(1 / 2 : ℂ) else 0) * (1 : Op n) i j := by
  have e : (star (shift U μ) * star (shift U ν)) i j = 0 := by
    rw [← star_mul, Matrix.star_apply, forward_zero hn U ν μ h.symm, star_zero]
  simp only [wilsonDiff, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, forward_zero hn U μ ν h, e]
  by_cases d : μ = ν
  · subst ν
    rw [actual_shift_unitaryL, actual_shift_unitaryR, if_pos rfl]
    ring
  · rw [across_zero hn U d h, reverse_across_zero hn U d h, if_neg d]
    ring

/-- The scalar in front of the charge for paths of length at most three.
At greater lengths zero is a truncation, with the exact remainder below. -/
def backtrack : List (Fin 4) → ℂ
  | [] => 1
  | [μ, ν] => if μ = ν then -(1 / 2 : ℂ) else 0
  | _ => 0

def returnFactor (ds es : List (Fin 4)) : ℂ :=
  (-1 : ℂ) ^ es.length * backtrack (ds ++ es.reverse)

theorem double_charge (hn : 4 ≤ n) (U : Config n) (μ ν : Fin 4)
    {i j : Slot n} (h : i.1 = j.1) :
    (spinDiffs U [μ, ν] * (charge (n := n))) i j = backtrack [μ, ν] * charge i j := by
  change (wilsonDiff U μ * (wilsonDiff U ν * 1) * (charge (n := n))) i j = _
  rw [mul_one]
  have e : (wilsonDiff U μ * wilsonDiff U ν * (charge (n := n))) i j =
      ((backtrack [μ, ν] • (1 : Op n)) * (charge (n := n))) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases a : k.1 = j.1
    · rw [double_step hn U μ ν (h.trans a.symm), Matrix.smul_apply, smul_eq_mul, backtrack]
    · simp [charge, liftSpin, a]
  rw [e, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]

theorem backtrack_odd (l : List (Fin 4)) (h : Odd l.length) : backtrack l = 0 := by
  obtain ⟨m, hm⟩ := h
  match l with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
    simp only [List.length_cons, List.length_nil] at hm
    first | rfl | omega

theorem exact_return (hn : 4 ≤ n) (he : Even n) (U : Config n)
    (ds es : List (Fin 4)) (h : ds.length + es.length ≤ 3 ∨ Odd (ds.length + es.length))
    {i j : Slot n} (e : i.1 = j.1) :
    kernel U ds es i j = returnFactor ds es * charge i j := by
  by_cases hu : Odd (ds.length + es.length)
  · rw [kernel_odd he U ds es hu e, returnFactor, backtrack_odd _ (by simpa using hu),
      mul_zero, zero_mul]
  rw [kernel_path, returnFactor, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  have len : (ds ++ es.reverse).length = 0 ∨ (ds ++ es.reverse).length = 2 := by
    rw [List.length_append, List.length_reverse]
    have := h.resolve_right hu
    rw [Nat.odd_iff] at hu
    omega
  generalize ds ++ es.reverse = l at *
  rcases l with _|⟨μ, _|⟨ν, _|⟨ρ, l⟩⟩⟩
  · simp [spinDiffs, backtrack]
  · simp at len
  · exact double_charge hn U μ ν e
  · simp at len

end ExactContacts
