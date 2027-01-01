import TargetStressDecay.Sharp

/-! Read the low-energy condition and its rapid version from the original heat representatives. No new projection is attached to the point form. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def spectral (F : ι → ℝ → Op) := height (fun i => slice U (F i))

theorem finite_time (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i)) {E : ℝ} (p : 0 < E) :
    spectral U F E ≤ Real.exp 2 * height F (1/E) := by
  refine height_le fun i => ?_
  have v := observe U sp g (h i) (by positivity : 0 < 1/E) p
  rw [show 2*(1/E)*E = 2 by field_simp] at v
  exact v.trans (mul_le_mul_of_nonneg_left (le_height _ _ _) (Real.exp_pos _).le)

theorem heat_of_rapid (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i))
    {m : ℕ} (v : Rapid (spectral U F) m) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 1 ≤ r → height F r ≤ C / r^(5+M) := by
  obtain ⟨C,a,b⟩ := two_heat (windows U) (fun i => coherent U sp g (h i)) v M
  refine ⟨C,a,fun r s => height_le fun i => ?_⟩
  have p : 0 < r := by linarith
  have y := (b r s _ _ (factors U sp g p le_rfl le_rfl) i).2
  rw [identity U sp g (h i) p] at y
  exact y

end
end TargetStressDecay

#print axioms TargetStressDecay.spectral
#print axioms TargetStressDecay.finite_time
#print axioms TargetStressDecay.heat_of_rapid
