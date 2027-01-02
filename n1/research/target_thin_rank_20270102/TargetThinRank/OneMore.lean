import TargetThinRank.Fit

/-! One additional scalar measurement needs no uniformity over all auxiliary observables. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}
variable {Y : Ω → Submodule ℂ E} {ν : ℕ}

variable {g : E →L[ℂ] ℂ} {G : Ω → E →L[ℂ] ℂ}

def adjoin (F : I → E →L[ℂ] ℂ) (g : E →L[ℂ] ℂ) : Option I → E →L[ℂ] ℂ
  | none => g
  | some i => F i

theorem with_one (u : fits l A Y)
    (p : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ x ∈ Y k, ‖G k x‖ ≤ δ * ‖x‖) :
    fits l (fun k => adjoin (A k) (G k)) Y := by
  intro s δ d
  classical
  have h : ∀ᶠ k in l, ∀ i ∈ s, ∀ x ∈ Y k, ‖adjoin (A k) (G k) i x‖ ≤ δ * ‖x‖ := by
    apply (eventually_all_finset s).mpr
    rintro (_|i) _
    · exact p δ d
    · exact (u {i} δ d).mono fun _ t x hx => t x hx i (Finset.mem_singleton_self i)
  exact h.mono fun _ t x hx i hi => t i hi x hx

theorem no_more [FiniteDimensional ℂ E] [l.NeBot]
    (a : ∀ i, Tendsto (fun k => A k i) l (𝓝 (F i))) (b : Tendsto G l (𝓝 g))
    (u : fits l A Y) (r : ∀ᶠ k in l, Module.finrank ℂ (common F) ≤ Module.finrank ℂ (Y k))
    (p : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ x ∈ Y k, ‖G k x‖ ≤ δ * ‖x‖) :
    ∀ x ∈ common F, g x = 0 := by
  have z : ∀ i, Tendsto (fun k => adjoin (A k) (G k) i) l (𝓝 (adjoin F g i)) := by
    rintro (_|i)
    · exact b
    · exact a i
  have c : common (adjoin F g) ≤ common F :=
    fun _ h => mem_common.mpr fun i => mem_common.mp h (some i)
  have e := Submodule.eq_of_le_of_finrank_le c (rank_floor z (with_one u p) r)
  intro x hx
  rw [← e] at hx
  exact mem_common.mp hx none

end
end TargetThinRank

#print axioms TargetThinRank.adjoin
#print axioms TargetThinRank.with_one
#print axioms TargetThinRank.no_more
