import ThermalWords.Alternation
import ThermalWords.FromContact

/-! A downward recursion normalized only in top degree. This includes singular and odd-degree readings. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NeZero N] (M : Kernel N)
variable {x : Fin N → A} (L : A →ₗ[ℂ] ℂ)

theorem identify_top (h : Anti x) (w : Fin N → Fin N) :
    L (chain x w) = value M w * L (chain x id) := by
  by_cases e : Injective w
  · let π := Equiv.ofBijective w (Finite.injective_iff_bijective.mp e)
    change L (chain x π) = orderedWord N N M (fun i => basisRow (π i)) * _
    rw [full_sign h,top_word,map_smul,smul_eq_mul]
  · rw [no_repeats h e,top_repeat M e,zero_mul,map_zero]

def Rule (x : Fin N → A) : Prop :=
  ∀ (k : ℕ) (w : Fin k → Fin N) (b : Fin N), (∀ j, w j ≠ b) →
    (∑ j, M b j * L (chain x (Fin.addCases w ![b,j]))) = L (chain x w)

theorem identify (h : Anti x) (s : Skew M) (e : Rule M L x) (w : Fin k → Fin N) :
    L (chain x w) = value M w * L (chain x id) := by
  induction hq : N-k using Nat.strong_induction_on generalizing k with
  | h q ih =>
    rcases lt_trichotomy k N with hk|hk|hk
    · obtain ⟨b,hb⟩ : ∃ b, ∀ j, w j ≠ b := by
        by_contra! t
        have c := Fintype.card_le_of_surjective w t
        simp only [Fintype.card_fin] at c
        omega
      have t (v : Fin (k+2) → Fin N) := ih (N-(k+2)) (by omega) v rfl
      rw [← e _ w b hb,← extend_contact M s w b hb,Finset.sum_mul]
      simp_rw [t,mul_assoc]
    · subst k
      exact identify_top M L h w
    · rw [overflow h w hk,map_zero,value,word_empty_degree _ _ (by omega),zero_mul]

#print axioms ThermalWords.identify_top
#print axioms ThermalWords.Rule
#print axioms ThermalWords.identify

end ThermalWords
end
