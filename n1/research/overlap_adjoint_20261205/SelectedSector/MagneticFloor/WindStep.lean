import SelectedSector.CoverSum
import SelectedSector.AnalyticStep
import SelectedSector.WindIteration

/-! Vacuum energy, Lemma 1. The intermediate value is the P
step on the lifted A input. The same subtraction is made in
the two ends of the P line. This estimate needs no short zero
for the varied P rows. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
    [∀ s N, NormedSpace ℂ (X s N)]
    {A P : ∀ s N, ℂ × X s N} {H : Plateaus} {i s N : ℕ}
    {r : ℕ → ℕ} {a D B : ℝ}

def windStep (H : Plateaus) (i : ℕ) (r : ℕ → ℕ) (a D B : ℝ)
    (A P : ∀ s N, ℂ × X s N) : Prop :=
  (∀ N, coverRead (H.sites i N) (r N) a B (P N N) (A N N)) ∧
  ∀ N, ∀ s < N, ∃ y : ℂ × X s N,
    coverRead (H.sites i s) (r s) a B y (A s N) ∧
    ∃ R > 0, ∃ M : ℝ, 2*M/R ≤ Real.exp (D*((s:ℝ)+1)) ∧
      lineBound (P s N) y (dist (P (s+1) N) (A (s+1) N)) R M

def windCost (D b c B : ℝ) : ℝ :=
  ∑' j : ℕ, Real.exp (D*(j:ℝ)^2) * (B * Real.exp (-(c/2*b^j)))

theorem windStep.bound (h : windStep H i r a D B A P) (step : ∀ t, r (t+1) ≤ 2*r t)
    (large : 1 < (H.L₁:ℝ)/2) (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B) (hs : s ≤ N) :
    let c := a*((H.sites i 0:ℝ)/(2*r 0+1:ℝ))
    let b := (H.L₁:ℝ)/2
    dist (P s N) (A s N) ≤ windCost D b c B * Real.exp (-(c/2*b^s)) := by
  intro c b
  have hn : 0 < H.n₀ := lt_of_lt_of_le (by decide) H.floor
  have hc : 0 < c := by unfold c Plateaus.sites; positivity
  refine wind_tail (d:=fun j => dist (P j N) (A j N)) hD large hc hB
    (fun _ => dist_nonneg) ((h.1 N).bound step ha.le) ?_ hs
  intro j hj
  obtain ⟨y,hy,R,hR,M,hM,hl⟩ := h.2 N j hj
  exact (dist_triangle _ y _).trans (add_le_add
    ((line_bound dist_nonneg hR hl).trans (mul_le_mul_of_nonneg_right hM dist_nonneg))
    (hy.bound step ha.le))

#print axioms XuGap.SelectedSector.windStep
#print axioms XuGap.SelectedSector.windCost
#print axioms XuGap.SelectedSector.windStep.bound
end XuGap.SelectedSector
