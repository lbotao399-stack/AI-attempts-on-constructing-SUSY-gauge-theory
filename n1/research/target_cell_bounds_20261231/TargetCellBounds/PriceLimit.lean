import TargetCellBounds.BoardLaw
import TargetCellBounds.BoardPrice

/-! Use a vanishing positive increment so that the bound covers cells with zero weight. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {F : (Index → X) → ℝ}

theorem pure_larger (h : PureEstimate H Ty F w) (hw : ∀ x, 0 ≤ w x)
    {ε : ℝ} (he : 0 ≤ ε) : PureEstimate H Ty F (fun x => w x + ε) := by
  intro a ha ht
  refine (h a ha ht).trans ?_
  exact Finset.prod_le_prod (fun _ _ => hw _) (fun _ _ => le_add_of_nonneg_right he)

theorem price_limit (H : ℕ) [NeZero H] (w : X → ℝ) (a : Index → X) {C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → C ≤ price H (fun x => w x + ε) a) : C ≤ price H w a := by
  have hc : Continuous fun ε => price H (fun x => w x + ε) a := by
    unfold price
    fun_prop
  have ht := hc.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto (show Tendsto (fun ε => price H (fun x => w x + ε) a) (𝓝[>] 0)
    (𝓝 (price H w a)) from by simpa using ht.tendsto)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact he.mono fun ε hε => h ε hε

end
end TargetReconstruction.Cells
