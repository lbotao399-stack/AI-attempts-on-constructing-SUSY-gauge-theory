import ChargeLimit.FluxCoordinates

/-! Formal time and one spatial derivative on finite words.
Their symmetry after inserting positive heat follows by differentiating
the reflected scalar identities, even for a degenerate Gram form. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Jets
open Complex
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r c : ℝ}
variable {H P : D →ₗ[ℂ] D} {a : Three} {x y : D} {j k m n : ℕ}

structure Motion (G : Entries D) (S : ℝ → Three → D → D)
    (H P : D →ₗ[ℂ] D) (a : Three) : Prop where
  gram : Gram G
  shifts : ShiftLaw G S
  unit : ‖a‖ = 1
  commute : ∀ x, P (H x) = H (P x)
  time : ∀ t, 0 < t → ∀ x y, HasDerivAt (fun s => G x (S s 0 y)) (-G x (S t 0 (H y))) t
  space : ∀ t, 0 < t → ∀ x y r, HasDerivAt (orbitEntry G S t a x y)
    (I * G x (S t (r • a) (P y))) r

def SymmetricAt (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (H : D →ₗ[ℂ] D) : Prop :=
  ∀ x y, G x (S t 0 (H y)) = G (H x) (S t 0 y)

namespace Motion
variable (b : Motion G S H P a)
include b

theorem sym_time (ht : 0 < t) : SymmetricAt G S t H := by
  intro x y
  have he := (b.time t ht x y).unique ((b.time t ht y x).star.congr_of_eventuallyEq
    (by
      filter_upwards [lt_mem_nhds ht] with s hs
      simpa only [neg_zero] using b.shifts.swapped b.gram hs 0 y x))
  rw [star_neg] at he
  rw [b.shifts.swapped b.gram ht 0 (H x),neg_zero,star_star] at he
  exact neg_injective he

lemma space_zero (ht : 0 < t) (x y : D) :
    HasDerivAt (orbitEntry G S t a x y) (I * G x (S t 0 (P y))) 0 := by
  simpa only [zero_smul] using b.space t ht x y 0

theorem sym_space (ht : 0 < t) : SymmetricAt G S t P := by
  intro x y
  have he := (b.space_zero ht x y).unique
    ((Polar.reverse_derivative (b.space_zero ht y x)).congr_of_eventuallyEq (by
      refine Eventually.of_forall fun r => ?_
      dsimp only [orbitEntry]
      rw [neg_smul]
      exact b.shifts.swapped b.gram ht _ _ _))
  rw [star_def,map_mul,conj_I,neg_mul,neg_neg,← star_def] at he
  rw [b.shifts.swapped b.gram ht 0 (P x),neg_zero,star_star] at he
  exact mul_left_cancel₀ I_ne_zero he

lemma real_time (ht : 0 < t) (x y : D) :
    HasDerivAt (fun s => (G x (S s 0 y)).re) (-(G x (S t 0 (H y))).re) t := by
  exact reCLM.hasFDerivAt.comp_hasDerivAt _ (b.time t ht x y)

end Motion
end ChargeLimit.Heat.Jets
