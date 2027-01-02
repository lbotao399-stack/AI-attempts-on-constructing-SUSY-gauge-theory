import RegionalLaw.Transport

/-! On a closed parameter interval each outgoing exponential test is controlled by its precise incoming region. The same composed density acts at every parameter. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}
variable {d : ℕ} {A B H : ℝ}

structure Estimate (d : ℕ) (P : Config n → Config m → ℝ)
    (I : Finset (Plaquette n)) (O : Finset (Plaquette m)) (H A B : ℝ) : Prop where
  chain : BlockNoise.Chain d P
  width : 0 < H
  multiplier : 0 ≤ A
  expense : 0 ≤ B
  moment : ∀ r : ℝ, 0 ≤ r → r ≤ H → comparison P I O (r*A) r (r*B)

variable {k j : ℕ} [NeZero k] {U : Finset (Plaquette k)}
    (Q : Config m → Config k → ℝ)
    {K C D : ℝ}

theorem combine
    (l : Estimate d P I O H A B) (s : Estimate j Q O U K C D) :
    Estimate (d+j) (BlockNoise.compose P Q) I U (min K (H/max 1 C)) (C*A) (D+C*B) := by
  have ha := l.width
  have hC := s.multiplier
  have hm : 0 < max 1 C := lt_max_of_lt_left zero_lt_one
  refine ⟨.join l.chain s.chain,lt_min s.width (div_pos ha hm),
    mul_nonneg hC l.multiplier,add_nonneg s.expense (mul_nonneg hC l.expense),?_⟩
  intro r hr hk W
  have e := le_min_iff.mp hk
  have hrc : r*C ≤ H :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 C) hr).trans ((le_div_iff₀ hm).mp e.2)
  have f := BlockNoise.chain l.chain
  have a := positive Q (BlockNoise.chain s.chain) (s.moment r hr e.1)
    (BlockNoise.outgoing P f W) (fun V => (f.pos W V).le)
  refine a.trans ((mul_le_mul_of_nonneg_left
    (l.moment (r*C) (mul_nonneg hr hC) hrc W) (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← mul_assoc,← Real.exp_add,← mul_assoc r C A,mul_add r D,← mul_assoc r C B]

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.Estimate
#print axioms XuGap.RegionalLaw.combine
