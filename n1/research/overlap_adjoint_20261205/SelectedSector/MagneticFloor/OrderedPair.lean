import SelectedSector.BraReading
import SelectedSector.OrderedRead

/-! The assignments, including the choice of terms at each
degree, must be identical for the two inputs. This is used even
when the two arrays have separate scalars. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : ℕ → Type} [∀ N, NormedAddCommGroup (E N)] [∀ N, NormedSpace ℂ (E N)]
    {x y : ∀ N, E N} {f g : ℕ → ℂ}

def orderedPair (x y : ∀ N, E N) (f g : ℕ → ℂ) : Prop :=
  ∃ M B R : ℝ, 0 ≤ R ∧ ∀ᶠ N in atTop,
    ‖x N‖ ≤ R ∧ ‖y N‖ ≤ R ∧
    ∃ p : OrderedRead (E N) M B, p.value (x N) = f N ∧ p.value (y N) = g N

theorem orderedPair.read (h : orderedPair x y f g) : braPair x y f g := by
  obtain ⟨M,B,R,hR,hp⟩ := h
  refine ⟨M,B,R,hR,?_⟩
  filter_upwards [hp] with N hN
  obtain ⟨hx,hy,p,hf,hg⟩ := hN
  refine ⟨hx,hy,p.series,p.price,?_⟩
  rw [←hf,←hg]
  exact ⟨p.converges _,p.converges _⟩

#print axioms XuGap.SelectedSector.orderedPair
#print axioms XuGap.SelectedSector.orderedPair.read
end XuGap.SelectedSector
