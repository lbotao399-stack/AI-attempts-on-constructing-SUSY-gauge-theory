import XuGap.PairLadder

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Rotation of arbitrary finite lists, including repeated labels
-/

variable {R J : Type} [Ring R] [Algebra ℂ R]

theorem combine_levels (F : R →ₗ[ℂ] ℂ) (A P Q S T : R) (j : ℤ) (t : ℂ)
    (hp : F (A * (P+Q) * S) = Complex.I ^ (j+1) * t * F (A * (P+Q) * T))
    (hm : F (A * (P-Q) * S) = Complex.I ^ (j+(-1)) * t * F (A * (P-Q) * T)) :
    F (A * P * S) = Complex.I ^ j * (t * Complex.I) * F (A * Q * T) := by
  rw [phase_up] at hp
  rw [phase_down] at hm
  simp only [mul_add,add_mul,map_add] at hp
  simp only [mul_sub,sub_mul,map_sub] at hm
  linear_combination (hp + hm) / 2

variable (F : R →ₗ[ℂ] ℂ) (G : R) (P Q : J → R)
    (hF : ∀ T, F (bracket G T) = 0) (hr : ∀ i, Rotating G (P i) (Q i))
include hF hr

theorem rotate_from (l : List J) (A : R) (j : ℤ) (ha : Level G A j) :
    F (A * (l.map P).prod) =
      Complex.I ^ j * Complex.I ^ l.length * F (A * (l.map Q).prod) := by
  induction l generalizing A j with
  | nil =>
    by_cases hj : j = 0
    · simp [hj]
    simp [level_vanish F G hF ha hj]
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc A,← mul_assoc A,
      List.length_cons,pow_succ]
    exact combine_levels F A (P x) (Q x) _ _ j _
      (ih _ _ (level_mul ha (hr x).up)) (ih _ _ (level_mul ha (hr x).down))

theorem rotate_list (l : List J) :
    F (l.map P).prod = Complex.I ^ l.length * F (l.map Q).prod := by
  simpa only [one_mul,zpow_zero] using rotate_from F G P Q hF hr l 1 0 (level_zero G)

#print axioms XuGap.OriginalMeasure.Occupied.combine_levels
#print axioms XuGap.OriginalMeasure.Occupied.rotate_from
#print axioms XuGap.OriginalMeasure.Occupied.rotate_list

end XuGap.OriginalMeasure.Occupied
