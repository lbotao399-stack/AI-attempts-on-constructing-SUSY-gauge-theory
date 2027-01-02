import TargetThinRows.Stencils
import TargetThinRows.Experiments

/-! Inputs before the coordinate matrix has been inverted. The residual need only disappear in the selected tests. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {J Ω : Type} [Fintype J] {b : Module.Basis J ℂ E} {B : ℝ}
    {l : Filter Ω} {S : Ω → Tower E ν}

abbrev Probes (S : Ω → Tower E ν) := ∀ k, Fin ν → (S k).Probe

def initial (l : Filter Ω) (b : Module.Basis J ℂ E) (S : Ω → Tower E ν)
    (p : Probes S) (B : ℝ) : Prop :=
  (∀ᶠ k in l, (∀ i j, ‖p k i ((S k).chain.column ((S k).last+1) (b j))‖ ≤ B) ∧
    ∀ i j, j < i → ‖p k i ((S k).rows j)‖ ≤ B) ∧
  (∀ i j, i ≤ j → Tendsto (fun k => p k i ((S k).rows j)) l (𝓝 (if i = j then 1 else 0))) ∧
  (∀ i j, Tendsto (fun k =>
    p k i ((S k).chain.rem ((S k).last+1) ((S k).rows j))) l (𝓝 0))

def cost (b : Module.Basis J ℂ E) (B : ℝ) := max 1 (max (stencilCost b B) (B + 1))

theorem read_ground {u : Probes S} (h : initial l b S u B) :
    leading l (fun k => (S k).ground)
      (fun k i => Tower.onColumn (S := S k) (u k i)) (cost b B) := by
  constructor
  · have ht : ∀ᶠ k in l, ∀ i j,
        ‖u k i ((S k).chain.rem ((S k).last+1) ((S k).rows j))‖ < 1 := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      exact (h.2.2 i j).norm.eventually (gt_mem_nhds (by simp))
    filter_upwards [h.1,ht] with k h₁ h₂
    constructor
    · intro i
      exact (by_stencil (b := b) _ (h₁.1 i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    intro i j hij
    rw [Tower.probe_formula]
    exact (norm_sub_le ..).trans ((add_le_add (h₁.2 i j hij) (h₂ i j).le).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  intro i j hij
  simp_rw [Tower.probe_formula]
  simpa only [sub_zero] using (h.2.1 i j hij).sub (h.2.2 i j)

end
end TargetThinRows

#print axioms TargetThinRows.Probes
#print axioms TargetThinRows.initial
#print axioms TargetThinRows.cost
#print axioms TargetThinRows.read_ground
