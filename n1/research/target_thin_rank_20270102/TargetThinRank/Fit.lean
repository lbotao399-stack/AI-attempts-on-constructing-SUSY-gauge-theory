import TargetThinRank.Reverse
import TargetThinNull.Lift

/-! Convergence of the planes with a single linear lift valid on their entire limit. -/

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

def fits (l : Filter Ω) (A : Ω → I → E →L[ℂ] ℂ) (Y : Ω → Submodule ℂ E) : Prop :=
  ∀ s : Finset I, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, passes (A k) s δ (Y k)

theorem rank_floor [FiniteDimensional ℂ E] [l.NeBot]
    (f : ∀ i, Tendsto (fun k => A k i) l (𝓝 (F i))) (p : fits l A Y)
    (d : ∀ᶠ k in l, ν ≤ Module.finrank ℂ (Y k)) :
    ν ≤ Module.finrank ℂ (common F) :=
  lower_bound f fun s δ h => (d.and (p s δ h)).frequently.mono fun _ a => ⟨_,a⟩

theorem linear_lift [FiniteDimensional ℂ E]
    (h : IsCompl (common F) K)
    (f : ∀ i, Tendsto (fun k => A k i) l (𝓝 (F i))) (p : fits l A Y)
    (d : ∀ᶠ k in l, Module.finrank ℂ (common F) ≤ Module.finrank ℂ (Y k))
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k in l, ∃ J : common F ≃ₗ[ℂ] Y k, ∀ x : common F,
      (common F).projectionOnto K h (J x) = x ∧ ‖(J x : E) - x‖ ≤ ε * ‖x‖ := by
  obtain ⟨s,B,b,_,t⟩ := width h f
  have q := lt_min (half_pos e) (by norm_num : (0 : ℝ) < 1/2)
  have u := div_pos q b
  filter_upwards [d,t _ u,p s _ u] with k dk z r
  have g := z _ r
  rw [mul_div_cancel₀ _ b.ne'] at g
  obtain ⟨J,j⟩ := recover (R := (common F).projectionOnto K h) dk q (min_le_right _ _) g
  refine ⟨J,fun x => ⟨(j x).1,(j x).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right
    (by linarith [min_le_left (ε/2) (1/2 : ℝ)]) (norm_nonneg x)

end
end TargetThinRank

#print axioms TargetThinRank.fits
#print axioms TargetThinRank.rank_floor
#print axioms TargetThinRank.linear_lift
