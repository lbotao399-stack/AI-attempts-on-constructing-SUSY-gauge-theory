import TargetThinRows.Front

/-! A later input need only have small readings in earlier blocks. Later-block responses may oscillate with the cutoff. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {U : Fin ν → E} {B b : ℝ}
variable {Ω : Type} {l : Filter Ω} {R : Ω → Fin ν → E}
  {P : Ω → Fin ν → E →L[ℂ] ℂ}

def leading (l : Filter Ω) (R : Ω → Fin ν → E) (P : Ω → Fin ν → E →L[ℂ] ℂ)
    (B : ℝ) : Prop :=
  (∀ᶠ k in l, (∀ i, ‖P k i‖ ≤ B) ∧ ∀ i j, j < i → ‖P k i (R k j)‖ ≤ B) ∧
  ∀ i j, i ≤ j → Tendsto (fun k => P k i (R k j)) l (𝓝 (if i = j then 1 else 0))

theorem leading_gap (h : leading l R P B) (j : Fin ν) :
    Tendsto (fun k => front (measured (R k) (P k)) j - measured (R k) (P k) j)
      l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hij : i ≤ j
  · have hv := (h.2 i j hij).const_sub (if i = j then (1 : ℂ) else 0)
    simpa only [Pi.sub_apply,front,if_pos hij,measured,sub_self,Pi.zero_apply] using hv
  · simpa only [Pi.sub_apply,front,if_neg hij,sub_self,Pi.zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : Ω => (0:ℂ)) l (𝓝 0))

theorem leading_loss (h : leading l R P B) :
    Tendsto (fun k => ∑ j, ‖front (measured (R k) (P k)) j - measured (R k) (P k) j‖)
      l (𝓝 0) := by
  simpa only [norm_zero,Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun j _ => (leading_gap h j).norm)

end
end TargetThinRows

#print axioms TargetThinRows.leading
#print axioms TargetThinRows.leading_gap
#print axioms TargetThinRows.leading_loss
