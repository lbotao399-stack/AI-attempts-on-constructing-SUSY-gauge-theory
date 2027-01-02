import TargetThinRows.Extension
import TargetThinRank.Extract

/-! An independently measured lower bound supplies the exact triangular observers required by the dimension theorem. -/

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

theorem coordinates (h : TargetThinRank.lower U b) (hb : 0 < b) :
    ∃ P : Fin ν → E →L[ℂ] ℂ, triangular U P b⁻¹ := by
  classical
  choose f hf e using extend_component h hb
  have comp (i j : Fin ν) : f i (U j) = if i = j then 1 else 0 := by
    have ht : synthesis U (Pi.single j 1) = U j := by
      simp [synthesis,Pi.single_apply,ite_smul]
    rw [← ht,e]
    exact Pi.single_apply _ _ _
  refine ⟨f,fun i => ⟨hf i, by simp [comp],?_,?_⟩⟩
  · exact fun j lt => by rw [comp,if_neg (ne_of_lt lt)]
  · intro j lt
    rw [comp,if_neg (ne_of_gt lt),norm_zero]
    exact (inv_pos.mpr hb).le

theorem duals {Ω : Type} {l : Filter Ω} {R : Ω → Fin ν → E} (hb : 0 < b)
    (h : ∀ᶠ k in l, TargetThinRank.lower (R k) b) :
    ∃ P : Ω → Fin ν → E →L[ℂ] ℂ, ∀ᶠ k in l, triangular (R k) (P k) b⁻¹ := by
  classical
  have point (k : Ω) : ∃ p : Fin ν → E →L[ℂ] ℂ, TargetThinRank.lower (R k) b →
      triangular (R k) p b⁻¹ := by
    by_cases hk : TargetThinRank.lower (R k) b
    · obtain ⟨p,hp⟩ := coordinates hk hb
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun r => False.elim (hk r)⟩
  choose P e using point
  exact ⟨P,h.mono e⟩

end
end TargetThinRows

#print axioms TargetThinRows.coordinates
#print axioms TargetThinRows.duals
