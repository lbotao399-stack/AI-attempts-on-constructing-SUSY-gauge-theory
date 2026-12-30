import XuGap.TransportNormalization
import XuGap.TransportScale

/-! Build the simultaneous bound from the normalized elementary prices and the genuine inputs. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


variable {L : ℕ → Level Ω} {n : ℕ}

theorem record_level {l : Level Ω} {D x : ℝ}
    (hx : 0 ≤ x) (hd : l.penalty = (4+1/4)*x) (hs : (l.count:ℝ) ≤ D * Real.exp (4*x))
    (ht : ∀ i ∈ Finset.range l.count, tag (l.test i) x)
    (hc : ∀ i ∈ Finset.range l.count, Nonempty (Ledger μ (l.test i) x) ∨
      (Integrable (raw (l.test i)) μ ∧ (∫ y, raw (l.test i) y ∂μ) ≤ Real.exp (x/20))) :
    Receipt μ l D x := by
  refine ⟨hx,hd,hs,ht,?_,?_⟩
  · intro i hi
    rcases hc i hi with hd' | h
    · obtain ⟨d⟩ := hd'
      exact d.integrable
    exact h.1
  intro i hi
  rcases hc i hi with hd' | h
  · obtain ⟨d⟩ := hd'
    exact history_bound d
  exact h.2

theorem record_history {D x s : ℝ} {y : ℕ → ℝ}
    (hD : 0 ≤ D) (hs : 0 < s)
    (hx : D * Real.exp (-(1/4*x)) ≤ (1-1/2)*(1-Real.exp (-(1/4*s))))
    (hy : ∀ j ∈ Finset.range (n+1), x + (j:ℝ)*s ≤ y j)
    (h : ∀ j ∈ Finset.range (n+1), Receipt μ (L j) D (y j)) :
    Nonempty (Tests μ L n) :=
  ⟨⟨D,x,s,y,hD,hs,hx,hy,h⟩⟩

#print axioms XuGap.LocalIndex.record_level
#print axioms XuGap.LocalIndex.record_history

end XuGap.LocalIndex
end
