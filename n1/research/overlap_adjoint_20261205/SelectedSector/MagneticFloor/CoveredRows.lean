import SelectedSector.WindStep
import SelectedSector.WindingRows

/-! Vacuum energy (7b). Use the two winding comparisons on the
same physical mesh. The scalar is a coordinate in the supplied
norm, including the first step and the flat scalar. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)]
    {A T P U : ∀ s N, ℂ × X s N} {H : EveryDepth} {i : ℕ}

theorem EveryDepth.half_scale (H : EveryDepth) : 1 < (H.P.L₁:ℝ)/2 := by
  have h : 3 ≤ H.P.L₁ := by rw [H.scale]; exact Nat.le_self_pow H.pos.ne' _
  have h' : (3:ℝ) ≤ H.P.L₁ := by exact_mod_cast h
  linarith

structure CoveredRows (H : EveryDepth) (i : ℕ) (A T P U : ∀ s N, ℂ × X s N) where
  r : ℕ → ℕ
  step : ∀ t, r (t+1) ≤ 2*r t
  a : ℝ
  D : ℝ
  B : ℝ
  positive : 0 < a
  cost : 0 ≤ D
  nonneg : 0 ≤ B
  first : windStep H.P i r a D B A P
  second : windStep H.P i r a D B T U
  ap : ∀ s, Tendsto (fun N => dist (A s N) (T s N)) atTop (𝓝 0)
  numbers : ℕ → ℕ → ℝ
  pos : ∀ s N, 0 ≤ numbers s N
  small : ∀ s, Tendsto (numbers s) atTop (𝓝 0)
  line : ∀ s : ℕ, ∀ᶠ N in atTop, ∃ R > 0, ∃ M : ℝ, 2*M/R ≤ Real.exp (D*((s:ℝ)+1)) ∧
    lineBound (P s N) (U s N) (dist (P (s+1) N) (U (s+1) N) + numbers s N) R M

def CoveredRows.rows (h : CoveredRows H i A T P U) : WindingRows A T P U where
  b := (H.P.L₁:ℝ)/2
  c := h.a*((H.P.sites i 0:ℝ)/(2*h.r 0+1:ℝ))/2
  W := 2*windCost h.D ((H.P.L₁:ℝ)/2) (h.a*((H.P.sites i 0:ℝ)/(2*h.r 0+1:ℝ))) h.B
  D := h.D
  base := H.half_scale
  positive := by
    have hn : 0 < H.P.n₀ := lt_of_lt_of_le (by decide) H.P.floor
    have := h.positive
    unfold Plateaus.sites
    positivity
  cost := h.cost
  ap := h.ap
  numbers := h.numbers
  pos := h.pos
  small := h.small
  wind N s hs := by
    rw [two_mul,add_mul]
    exact add_le_add
      (h.first.bound h.step H.half_scale h.positive h.cost h.nonneg hs)
      (h.second.bound h.step H.half_scale h.positive h.cost h.nonneg hs)
  line := h.line

#print axioms XuGap.SelectedSector.EveryDepth.half_scale
#print axioms XuGap.SelectedSector.CoveredRows
#print axioms XuGap.SelectedSector.CoveredRows.rows
end XuGap.SelectedSector
