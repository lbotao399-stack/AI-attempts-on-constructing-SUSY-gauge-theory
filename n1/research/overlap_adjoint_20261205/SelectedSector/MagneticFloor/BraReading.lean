import SelectedSector.BraDifference
import SelectedSector.CompensatedDensity

/-! At a fixed coupling and volume the degree maps may vary
with the cutoff. Both arguments use the same ordered maps. Neither
input is required to converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : ℕ → Type} [∀ N, NormedAddCommGroup (E N)] [∀ N, NormedSpace ℂ (E N)]
    {x y : ∀ N, E N} {f g : ℕ → ℂ}

def braPair (x y : ∀ N, E N) (f g : ℕ → ℂ) : Prop :=
  ∃ A B R : ℝ, 0 ≤ R ∧ ∀ᶠ N in atTop, ‖x N‖ ≤ R ∧ ‖y N‖ ≤ R ∧
    ∃ p : FormalMultilinearSeries ℂ (E N) ℂ,
      (∀ n, ‖p n‖ ≤ A*(B^n/(n.factorial:ℝ))) ∧
      HasSum (fun n => p n fun _ => x N) (f N) ∧ HasSum (fun n => p n fun _ => y N) (g N)

theorem braPair.difference (b : braPair x y f g)
    (lim : Tendsto (fun N => dist (x N) (y N)) atTop (𝓝 0)) :
    Tendsto (fun N => f N - g N) atTop (𝓝 0) := by
  obtain ⟨A,B,R,hr,b⟩ := b
  refine vanishing_bound (g:=fun N => A*B*Real.exp (B*R)*dist (x N) (y N)) ?_ ?_
  · simpa only [mul_zero] using lim.const_mul (A*B*Real.exp (B*R))
  filter_upwards [b] with N h
  obtain ⟨hx,hy,p,hp,hf,hg⟩ := h
  exact bra_difference hr hx hy hp hf hg

#print axioms XuGap.SelectedSector.braPair
#print axioms XuGap.SelectedSector.braPair.difference
end XuGap.SelectedSector
