import ChargedWave.Trace
import ChargedWave.Trajectory

/-! The two off-diagonal entries have distinct errors. Only their sum and difference, and the trace on the diagonal, enter the price. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} (R : Renormalization tr) (n : Names)
  (f g : Test) (h : ℝ) (l : Chart)

def Comparison (α δ ε : ℝ) (m i N : ℕ) : Prop :=
  let z := carried (l.step i N) n.φ n.φb (l.tier m)
  TraceTest (measured R f g h m i N) z.1 z.2 α δ ε

theorem measured_near {m i N : ℕ} {α δ ε : ℝ}
    (v : Comparison R n f g h l α δ ε m i N) :
    Near (finite R n f g h l m i N) α δ ε :=
  near_of_trace _ _ _ v

variable {R n f g h l}

theorem comparison_source {a A C α δ ε : ℝ}
    (o : TimeOrdered ![f,g]) (hp : 0 < h) (pa : 0 < a)
    (price : Along (Window l a A C))
    (pe : 0 < ε) (u : 2*ε ≤ α) (v : 2*ε ≤ δ)
    (cols : Along (Comparison R n f g h l α δ ε)) : Source R n := by
  refine ⟨f,g,o,h,hp,l,a,A,C,3*ε,2*ε,2*max α δ + ε,pa,by positivity,?_⟩
  apply (price.and cols).mono
  exact fun _ _ _ x => ⟨x.1,bounds_of_near pe u v (le_max_left _ _)
    (le_max_right _ _) (measured_near _ _ _ _ _ _ x.2)⟩

theorem limit_source {a A C α δ : ℝ}
    (o : TimeOrdered ![f,g]) (hp : 0 < h) (pa : 0 < a)
    (price : Along (Window l a A C)) (u : 0 < α) (v : 0 < δ)
    (cols : ∀ ε : ℝ, 0 < ε → Along (Comparison R n f g h l α δ ε)) : Source R n := by
  have p := lt_min u v
  apply comparison_source o hp pa price (half_pos p) _ _ (cols _ (half_pos p))
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_left _ _
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_right _ _

end ChargedWave

#print axioms ChargedWave.measured_near
#print axioms ChargedWave.comparison_source
#print axioms ChargedWave.limit_source
