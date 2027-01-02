import TargetThinAnnihilator.MixBound

/-! Compare absolute masses of bare and centered probes of the physical lattice at any cutoff. The empty word keeps the vacuum term. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def centeredPrice (β : ℝ) (c : SU2 → ℝ) (P : List (Component N)) :=
  variation β c (fun _ => foldAux (charge N) (P.map X).prod)

theorem no_pair_price {P : List (Component N)} (h : countCuts P [] = 0) :
    variation β c (fun _ => word P) = centeredPrice β c P := by
  rw [← plain, no_pairs h, List.append_nil, phased]
  rfl

theorem raw_price (hc : IsCutoff c) {P : List (Component N)} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ l : List (Component N), l.Sublist P → preserves P l →
      l.length % 2 = P.length % 2 → centeredPrice β c l ≤ B) :
    variation β c (fun _ => word P) ≤ 2 ^ (P.length / 2) * B := by
  by_cases hp : P.Nodup
  · rw [← plain]
    refine (mixed_bound hc hb P [] ?_).trans ?_
    · intro l hl keep he
      rw [phased]
      exact h l (by simpa using hl) (by simpa using keep) (by simpa using he)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (count_half hp)) hb
  · simp only [word_repeat hp, variation, density, mul_zero, map_zero, norm_zero,
      integral_zero]
    positivity

theorem fixed_price (hc : IsCutoff c) {m : ℕ} {P : List (Component N)}
    (hm : P.length ≤ m) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ l : List (Component N), l.length ≤ m → centeredPrice β c l ≤ B) :
    variation β c (fun _ => word P) ≤ 2 ^ (m/2) * B := by
  refine (raw_price hc hb (fun l hl _ _ => h l (hl.length_le.trans hm))).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hb

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.centeredPrice
#print axioms TargetThinAnnihilator.no_pair_price
#print axioms TargetThinAnnihilator.raw_price
#print axioms TargetThinAnnihilator.fixed_price
