import TargetReconstruction.Statements.AuxiliaryTwistSplit
import AuxBoundary.ReflectedFineHaar

/-! The corner flux flips the boundary links in just the positive half of the Wilson weight. -/

namespace TargetReconstruction.Step05
open Paper AuxBoundary
noncomputable section

namespace Haar

variable {N : ℕ+}

private lemma central (g : SU2) : g * minusOne = minusOne * g := by
  apply Subtype.ext
  change g.val * (-1) = (-1) * g.val
  simp

private lemma square : minusOne * minusOne = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
  simp

lemma flip_twice (U : GaugeField N) : flipLinks (flipLinks U) = U := by
  funext e
  simp only [flipLinks]
  split <;> simp [← mul_assoc, square]

private lemma cancel_sign (a b : SU2) :
    minusOne * a * (minusOne * b)⁻¹ = a * b⁻¹ := by
  rw [mul_inv_rev, mul_assoc, ← mul_assoc a, ← central, mul_assoc, inv_mul_cancel, mul_one]

private lemma pull (a b : SU2) : a * (minusOne * b) = minusOne * (a * b) := by
  rw [← mul_assoc, central, mul_assoc]

private lemma shift_zero (x : FineSite N) (i j : Fin 4) (h : i ≠ j) :
    ((x + unitStep (N:=N*2) i) j = 0) ↔ x j = 0 := by
  rw [← ZMod.val_eq_zero, val_shift_axis (N:=N) x j i h, ZMod.val_eq_zero]

private lemma tangent_flip (U : GaugeField (N*2)) (x : FineSite N) (i j : Fin 4)
    (h : i < j) (hj : j ≠ 3) :
    plaquette (flipLinks U) x i j = plaquette U x i j := by
  have hi : i ≠ 3 := by omega
  by_cases hi1 : i = 1
  · subst i
    have hj1 : j ≠ 1 := h.ne.symm
    simp only [plaquette, flipLinks, hj1, false_and, if_false, shift_zero x j 1 hj1,
      shift_zero x j 3 hj]
    split
    · rw [pull, mul_assoc minusOne, cancel_sign]
    · rfl
  by_cases hj1 : j = 1
  · subst j
    simp only [plaquette, flipLinks, hi1, false_and, if_false, shift_zero x i 1 hi1,
      shift_zero x i 3 hi]
    split
    · rw [pull, mul_assoc minusOne (U (x,1)), cancel_sign]
    · rfl
  simp [plaquette, flipLinks, hi1, hj1]

private lemma plus_flip (U : GaugeField (N*2)) (x : FineSite N) (i j : Fin 4)
    (h : i < j) (hp : faceTag 3 (N:=N) (x,i,j) = .plus) :
    plaquette (flipLinks U) x i j = cornerSign x i j * plaquette U x i j := by
  by_cases hj : j = 3
  · subst j
    have ht : (x 3).val < N.val := by
      simpa [faceTag, normalTag] using hp
    have hn : (x + unitStep (N:=N*2) 3) 3 ≠ 0 := by
      intro hz
      have he := (ZMod.val_eq_zero _).mpr hz
      rw [val_shift_normal (N:=N) x 3, Nat.mod_eq_of_lt (by omega)] at he
      omega
    simp only [plaquette, flipLinks, cornerSign, hn, and_false, if_false,
      show (3 : Fin 4) ≠ 1 by decide, false_and, true_and, eq_self]
    split <;> simp [mul_assoc]
  simp [tangent_flip U x i j h hj, cornerSign, hj]

private lemma corner_tag (x : FineSite N) (i j : Fin 4)
    (h : faceTag 3 (N:=N) (x,i,j) ≠ .plus) : cornerSign x i j = 1 := by
  apply if_neg
  rintro ⟨rfl,rfl,_,hx⟩
  have hz := (ZMod.val_eq_zero _).mpr hx
  exact h (by simp only [faceTag, normalTag, hz, N.pos, if_true, or_true, eq_self])

private lemma boundary_flip (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    slabWeight 3 .boundary β c (flipLinks U) = slabWeight 3 .boundary β c U := by
  apply Finset.prod_congr rfl
  rintro ⟨x,i,j⟩ _
  by_cases hb : faceTag 3 (N:=N) (x,i,j) = .boundary
  · have hj : j ≠ 3 := by
      rintro rfl
      simp [faceTag, normalTag] at hb
      split at hb <;> contradiction
    simp only [hb, if_true, faceWeight]
    split
    · rw [tangent_flip U x i j (by assumption) hj]
    · rfl
  simp [hb]

lemma corner_factor (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    cornerWeight β c U = slabWeight 3 .boundary β c U *
      slabWeight 3 .plus β c (flipLinks U) * slabWeight 3 .minus β c U := by
  unfold cornerWeight slabWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  rintro ⟨x,i,j⟩ _
  by_cases hij : i < j
  · cases ht : faceTag 3 (N:=N) (x,i,j) with
    | plus => simp [faceWeight, gaugeFactor, hij, plus_flip U x i j hij ht]
    | boundary | minus =>
      simp [faceWeight, gaugeFactor, corner_tag (N:=N) x i j (by rw [ht]; decide)]
  · simp [faceWeight, hij]

def flipBoundary (G : BField N 3) : BField N 3 :=
  fun e => if e.val.2 = 1 ∧ e.val.1 1 = 0 ∧ e.val.1 3 = 0 then minusOne * G e else G e

lemma flipBoundary_twice (G : BField N 3) : flipBoundary (flipBoundary G) = G := by
  funext e
  simp only [flipBoundary]
  split <;> simp [← mul_assoc, square]

lemma flip_mul (U : GaugeField N) : flipLinks 1 * U = flipLinks U := by
  funext e
  simp only [Pi.mul_apply, flipLinks, Pi.one_apply]
  split <;> simp

lemma flip_merge (G : BField N 3) (x : PField N 3) (y : MField N 3) :
    flipLinks (merge G x y) = merge (flipBoundary G) x y := by
  funext e
  have hb (h : e.2 = 1 ∧ e.1 1 = 0 ∧ e.1 3 = 0) : linkTag 3 e = .boundary := by
    have hz := (ZMod.val_eq_zero _).mpr h.2.2
    simp only [linkTag, tangentTag, h.1, hz, if_false, if_true, eq_self, true_or,
      show (1 : Fin 4) ≠ 3 by decide]
  cases he : linkTag 3 e with
  | boundary => simp only [flipLinks, merge_boundary _ _ _ _ he, flipBoundary]
  | plus =>
    rw [flipLinks, if_neg (fun h => by cases he.symm.trans (hb h))]
    simp only [merge_plus _ _ _ _ he]
  | minus =>
    rw [flipLinks, if_neg (fun h => by cases he.symm.trans (hb h))]
    simp only [merge_minus _ _ _ _ he]

lemma W0_flip (β : ℝ) (c : SU2 → ℝ) (G : BField N 3) :
    W0 β c (flipBoundary G) = W0 β c G := by
  unfold W0
  rw [← flip_merge, boundary_flip]

lemma corner_reflected_factor (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (G : BField N 3) (x y : PField N 3) :
    cornerWeight β c (merge G x (reflectHalf N 3 y)) =
      W0 β c G * Wplus β c (flipBoundary G) x * Wplus β c G y := by
  rw [corner_factor, flip_merge, ← Wminus_reflected β hc G y]
  unfold W0 Wplus Wminus
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · apply slabWeight_agree (N:=N) 3
    intro e he
    have hb : linkTag 3 e = .boundary := he.elim id id
    simp only [merge_boundary _ _ _ _ hb]
  · apply slabWeight_agree (N:=N) 3
    intro e he
    rcases he with he|he
    · simp only [merge_boundary _ _ _ _ he]
    · simp only [merge_plus _ _ _ _ he]
  · apply slabWeight_agree (N:=N) 3
    intro e he
    rcases he with he|he
    · simp only [merge_boundary _ _ _ _ he]
    · simp only [merge_minus _ _ _ _ he]

end Haar
end
end TargetReconstruction.Step05
