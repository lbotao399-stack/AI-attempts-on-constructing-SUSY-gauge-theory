import SelectedSector.AnalyticStep
import SelectedSector.WindingLimit

/-! One extracted scalar per root and the remaining arrays at each
level of the same geometry. A and T are original and comparison in
AP, P and U are their magnetic counterparts. Distances include the
scalar and all residual coordinates in the prescribed units. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)]
    {A T P U : ∀ s N, ℂ × X s N}

structure WindingRows (A T P U : ∀ s N, ℂ × X s N) where
  b : ℝ
  c : ℝ
  W : ℝ
  D : ℝ
  base : 1 < b
  positive : 0 < c
  cost : 0 ≤ D
  ap : ∀ s, Tendsto (fun N => dist (A s N) (T s N)) atTop (𝓝 0)
  numbers : ℕ → ℕ → ℝ
  pos : ∀ s N, 0 ≤ numbers s N
  small : ∀ s, Tendsto (numbers s) atTop (𝓝 0)
  wind : ∀ N, ∀ s ≤ N, dist (P s N) (A s N) + dist (U s N) (T s N) ≤ W*Real.exp (-(c*b^s))
  line : ∀ s : ℕ, ∀ᶠ N in atTop, ∃ R > 0, ∃ M : ℝ, 2*M/R ≤ Real.exp (D*((s:ℝ)+1)) ∧
    lineBound (P s N) (U s N) (dist (P (s+1) N) (U (s+1) N) + numbers s N) R M

variable (h : WindingRows A T P U)

include h in
theorem WindingRows.fixed (s : ℕ) :
    Tendsto (fun N => dist (P s N) (U s N)) atTop (𝓝 0) := by
  refine winding_limit (d:=fun j N => dist (P j N) (U j N))
    (r:=fun j N => Real.exp (h.D*((j:ℝ)+1)) * h.numbers j N) (W:=h.W)
    h.cost h.base h.positive (fun _ _ => dist_nonneg) h.ap ?_ ?_ ?_ s
  · intro j
    simpa only [mul_zero] using (h.small j).const_mul (Real.exp (h.D*((j:ℝ)+1)))
  · intro j
    filter_upwards [eventually_ge_atTop j] with N hj
    have ht := dist_triangle4 (P j N) (A j N) (T j N) (U j N)
    rw [dist_comm (T j N) (U j N)] at ht
    linarith only [ht,h.wind N j hj]
  · intro j
    filter_upwards [h.line j] with N hj
    obtain ⟨R,hR,M,hM,hf⟩ := hj
    have he := add_nonneg (dist_nonneg (x:=P (j+1) N) (y:=U (j+1) N)) (h.pos j N)
    rw [←mul_add]
    exact (line_bound he hR hf).trans (mul_le_mul_of_nonneg_right hM he)

#print axioms XuGap.SelectedSector.WindingRows
#print axioms XuGap.SelectedSector.WindingRows.fixed
end XuGap.SelectedSector
