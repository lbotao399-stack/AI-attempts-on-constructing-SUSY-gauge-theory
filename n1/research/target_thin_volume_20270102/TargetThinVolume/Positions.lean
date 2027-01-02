import TargetThinVolume.Half
import TargetThinVolume.Extraction

/-! Transfer exact fixed-period positions to asymptotic cutoff comparisons. No rate uniform in the period or in the placing is used. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
variable {F : (Index → X) → ℝ} {κ : ℝ}
open Filter Topology
variable {G : ℕ → (Index → X) → ℝ}
variable {Z : ℕ → ℂ} {N : ℕ → (Index → X) → ℂ} {v : ℂ}
open TargetReconstruction TargetGenerationWords
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ → ℝ}
  {S : ℕ → Word V → ℂ} {o : Ops V} {i : ℕ}
def positions (o : Ops V) (d : ℝ) (S : Word V → ℂ) (H : ℕ)
    (tag : X → Bool) (turn : Fin 4 → X → X) (F : (Index → X) → ℝ) : Prop :=
  (∀ μ a, tag (turn μ a) = tag a) ∧
  ∀ a, Tiling H (kind tag) a →
    (∀ q : Index, F (fun n => a (n+q)) = F a) ∧
    ∀ μ, halves o d S (F a) (F (up H turn μ a)) (F (dn H turn μ a))

omit [NeZero H] in
theorem compatible_of_positions (p : PeriodicLaws o d S)
    (h : positions o (d i) (S i) H tag turn F)
    (l : ∀ a, Tiling H (kind tag) a → Tendsto (fun n => G n a) atTop (𝓝 (F a))) :
    compatible H tag turn G := by
  have k : ∀ μ t a, kind tag t a → kind tag t (turn μ a) :=
    fun μ _ a z => (h.1 μ a).trans z
  refine ⟨h.1,fun a t => ⟨fun q => ?_,fun μ => ?_⟩⟩
  · simpa only [(h.2 a t).1 q,sub_self] using ((l _ (t.shift q)).sub (l a t))
  · have y := square p ((h.2 a t).2 μ)
    have e := (((l a t).pow 2).sub ((l _ (t.up k μ)).mul (l _ (t.dn k μ)))).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_right (sub_nonpos.mpr y)] at e

end
end TargetThinVolume

#print axioms TargetThinVolume.positions
#print axioms TargetThinVolume.compatible_of_positions
