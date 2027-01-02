import TargetThinNull.Estimates
import TargetThinNull.Test

/-! Period-dependent constants are fixed before varying the cutoff. A row need not be chosen measurably or pass for every cutoff. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

def cluster (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) {l : ℕ} (D : Fin l → SumOf X.R) (b : Fin l → ℂ) (q : Word X.R) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ i in atTop, ∃ (C K d : ℝ), 0 ≤ C ∧ 0 < d ∧
    ∃ᶠ j in atTop, ∃ a : Fin l → ℂ, ‖a - b‖ ≤ δ ∧
      estimates X c β (ψ i) (φ j) (combination a D) q C K d

theorem select (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    {l : ℕ} {D : Fin l → SumOf X.R} {b : Fin l → ℂ} {q : Word X.R}
    (t : cluster X c β φ ψ D b q) :
    trial X c β φ ψ D b q := by
  intro ε he
  apply (t ε he).mono
  rintro i ⟨C,K,d,c₀,hd,h⟩
  have e := (cost_zero C K hd).comp (inverse_spacing (hN (ψ i)) a (hp (ψ i)))
  apply (h.and_eventually (e.eventually (gt_mem_nhds he))).mono
  rintro j ⟨⟨b',near,w⟩,u⟩
  obtain ⟨s,z⟩ := combine w c₀ (hp _) (le_of_lt u)
  exact ⟨b',s,near,z⟩

end
end TargetThinNull

#print axioms TargetThinNull.cluster
#print axioms TargetThinNull.select
