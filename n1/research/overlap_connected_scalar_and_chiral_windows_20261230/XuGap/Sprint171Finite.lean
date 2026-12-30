import XuGap.Sprint171Perturbation
import XuGap.Sprint171Window

/-! Quantitative finite-regulator bounds for normalized external labels.
The input permits location-dependent complex errors. -/
noncomputable section
open Finset XuGap.Sprint110
namespace XuGap.Sprint171
variable {n : ℕ}

structure CloseTable (f g : Table (Fin n)) (t : ℝ) : Prop where
  body : f ∅ = 1
  omitError : ∀ T, ‖f T - reference n T‖ ≤ noise t T.card
  rootError : ∀ T, ‖g T - withRoot n T‖ ≤ noise t (T.card+1)

variable {f g : Table (Fin n)} {t : ℝ}

theorem CloseTable.sharp (h : CloseTable f g t) (hn : n ≤ 5) (S : Finset (Fin n)) :
    ‖jet f g S - plateau S.card‖ ≤ error t S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hs : S.card ≤ 5 := (card_le_univ S).trans (by simpa using hn)
    have hm : ∀ T ⊆ S, ‖forcing f g T‖ ≤ residual t T.card := by
      intro T ht
      apply (norm_sub_le (g T - withRoot n T) (conv (jet f g) (f - reference n) T)).trans
      refine add_le_add (h.rootError T) (conv_bound _ _ _ (amplitude t) (noise t) ?_)
      intro U hu
      rw [norm_mul]
      by_cases hx : U = T
      · subst U
        simp [h.body, reference, noise, evenM]
      have hus : U ⊂ S := ⟨hu.trans ht, fun hsu => hx (Subset.antisymm hu (ht.trans hsu))⟩
      have hb : ‖jet f g U‖ ≤ amplitude t U.card := by
        have ha := norm_add_le (jet f g U - plateau U.card) (plateau U.card)
        rw [sub_add_cancel] at ha
        exact ha.trans (add_le_add (ih U hus) le_rfl)
      exact mul_le_mul hb (h.omitError _) (norm_nonneg _) ((norm_nonneg _).trans hb)
    have hall := conv_bound (forcing f g) (inverseTable n) S (residual t)
      (fun j => ‖reciprocal j‖) (fun T ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hm T ht) (norm_nonneg _))
    rw [← perturbation hn f g h.body, Pi.sub_apply, error_formula t S.card hs] at hall
    rw [← jet_even S hs]
    exact hall

theorem CloseTable.four (h : CloseTable f g t) (hn : n = 3) :
    ‖jet f g univ - (-2)‖ ≤ 7*t+3*t^2 := by
  simpa only [card_univ, Fintype.card_fin, hn] using h.sharp (by omega) univ

theorem CloseTable.six (h : CloseTable f g t) (hn : n = 5) :
    ‖jet f g univ - 16‖ ≤ 91*t+105*t^2+30*t^3 := by
  simpa only [card_univ, Fintype.card_fin, hn] using h.sharp (by omega) univ

theorem finite_error {α : Type*} (X : Finset α) (p : α → Split (Fin n))
    (e : α → ℝ) (hn : n ≤ 5) (hc : ∀ x ∈ X, CloseTable (p x).full (p x).root (e x))
    {C : ℝ} (hb : ∑ x ∈ X, ‖(p x).w univ‖ ≤ C) :
    ∑ x ∈ X, ‖(p x).terminal univ - plateau n‖ ≤ C + ∑ x ∈ X, error (e x) n := by
  refine le_trans ?_ (add_le_add hb (le_refl (∑ x ∈ X, error (e x) n)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hj := (hc x hx).sharp hn univ
  rw [Split.extract, Pi.add_apply, card_univ, Fintype.card_fin] at hj
  have ht := norm_sub_le ((p x).terminal univ + (p x).w univ - plateau n) ((p x).w univ)
  rw [sub_right_comm, add_sub_cancel_right, add_comm] at ht
  exact ht.trans (add_le_add le_rfl hj)

end XuGap.Sprint171

#print axioms XuGap.Sprint171.CloseTable.sharp
#print axioms XuGap.Sprint171.CloseTable.four
#print axioms XuGap.Sprint171.CloseTable.six
#print axioms XuGap.Sprint171.finite_error
