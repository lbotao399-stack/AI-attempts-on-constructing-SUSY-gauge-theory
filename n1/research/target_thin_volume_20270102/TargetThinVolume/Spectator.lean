import TargetThinVolume.Reading

/-! Scalar corrections may produce a finite combination of shorter exterior words. Test the expansion against arbitrary forward bras before taking a triangle inequality. -/

namespace TargetThinVolume
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {σ : V → X.R}
  {o : Ops V} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {D : SumOf V}
open TargetThinQuotient
variable {κ : ℝ} {P : Word V → Prop} {L : List (Word V)}
variable {θ : Word V → Word V} {E : SumOf V}
omit [AddCommGroup V] [Module ℂ V]
def combination {l : ℕ} (a : Fin l → ℂ) (z : Fin l → SumOf V) : SumOf V :=
  (List.ofFn fun i => scale (a i) (z i)).flatten

theorem unit_read {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Word V → H} (r : realizes W' θ ρ) (p : legal [[]] E) :
    ‖read ρ [[]] E‖ = osNorm W' θ E := by
  have g : ∀ i : Fin [([] : Word V)].length,
      ‖read ρ [[]] E i‖ = osNorm W' θ E := by
    intro i
    have b : [([] : Word V)].get i = [] := by simp
    rw [norm_read r p i,b,show extend E [] = E by simp [extend]]
  have e : 0 ≤ osNorm W' θ E := Real.sqrt_nonneg _
  exact le_antisymm ((pi_norm_le_iff_of_nonneg e).mpr fun i => (g i).le)
    ((g 0).symm.trans_le (norm_le_pi_norm _ _))

theorem members {l : ℕ} {a : Fin l → ℂ} {z : Fin l → SumOf V}
    (q : legal [[]] (combination a z)) (i : Fin l) : legal [[]] (z i) := by
  intro w hw t ht
  refine q w hw (a i * t.1,t.2) ?_
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.combination
#print axioms TargetThinVolume.unit_read
#print axioms TargetThinVolume.members
