import XuGap.PermutedContacts
import XuGap.EquationSlot

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact source equations at any selected slot
-/

variable (r : XuGap.ActualU1FiniteRegulator) {k : ℕ}
  (F : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) (a : Fin (k+2)) (g : SourceRow r)
  (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig)

theorem slot_contacts (he : ∀ U, F U a = r.physicalEquationRow U (g U))
    (hF : InDomain r ⟨k+2,F⟩) (hc : Covered r c) (hg : Covered r g) :
    tested r ⟨k+2,F⟩ c S =
      orientation (slotMove a) *
        (tested r (earlier r F a) (paired r c (partner r F a) g) S -
          ∑ j, tested r (replaceSource r (earlier r F a) (partner r F a) j)
            (paired r c (fun U => (earlier r F a).rows U j) g) S) := by
  rw [recover_request r F a g he]
  exact permuted_contacts r (earlier r F a) c S (partner r F a) g (slotMove a)
    (earlier_domain r F a hF) hc (partner_covered r F a hF) hg

theorem slot_isolated (he : ∀ U, F U a = r.physicalEquationRow U (g U))
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, i ≠ a → Apart r (g U) (F U i)) :
    tested r ⟨k+2,F⟩ c S = 0 := by
  rw [recover_request r F a g he,tested_reorder]
  have b : tested r (insertEquation r (earlier r F a) (partner r F a) g) c S = 0 := by
    apply mixed_isolated
    intro U ha
    exact ⟨h U ha _ (partner_ne a),fun i => h U ha _ (earlier_ne a i)⟩
  rw [b,mul_zero]

theorem isolated_all_degrees {q : XuGap.ActualU1FiniteSourceRequest r} (i : Fin q.degree)
    (he : ∀ U, q.rows U i = r.physicalEquationRow U (g U))
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ j, j ≠ i → Apart r (g U) (q.rows U j)) :
    tested r q c S = 0 := by
  obtain ⟨d,f⟩ := q
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    cases d with
    | zero =>
      apply tested_invalid
      left
      change ¬ Even 1
      decide
    | succ k => exact slot_isolated r f i g c S he h

#print axioms XuGap.OriginalMeasure.slot_contacts
#print axioms XuGap.OriginalMeasure.slot_isolated
#print axioms XuGap.OriginalMeasure.isolated_all_degrees

end XuGap.OriginalMeasure
