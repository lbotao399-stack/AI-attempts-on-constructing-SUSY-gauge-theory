import SelectedSector.FourTurns
import SelectedSector.OrderedPair
import SelectedSector.WindingReading
import SelectedSector.CoveredRows

/-! Apply the four inequalities before removing the auxiliary
system. Both auxiliary readings use the same AP scalar subtraction.
The magnetic reading uses the prescribed difference of scalars
inside the terminal maps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

structure TwistComparison (H : EveryDepth) (i : ℕ) (β : ℕ → ℝ) (f g : ℕ → ℂ) where
  X : ℕ → ℕ → Type
  [group : ∀ s N, NormedAddCommGroup (X s N)]
  [linear : ∀ s N, NormedSpace ℂ (X s N)]
  A : ∀ s N, ℂ × X s N
  T : ∀ s N, ℂ × X s N
  P : ∀ s N, ℂ × X s N
  U : ∀ s N, ℂ × X s N
  steps : CoveredRows H i A T P U
  w : ℕ → ℝ
  a : ℕ → ℂ
  p : ℕ → ℂ
  planes : ∀ᶠ N in atTop, ∃ u ≥ 0, fourTurns (β N) u (a N) (p N)
  ap : orderedPair (A 0) (T 0) f (fun N => (Real.exp (-w N):ℂ)*a N)
  flux : orderedPair (P 0) (U 0) (windingReading (H.P.sites i 0) H.P.L₁ A P g)
    (windingReading (H.P.sites i 0) H.P.L₁ T U (fun N => (Real.exp (-w N):ℂ)*p N))

variable {H : EveryDepth} {i : ℕ} {β : ℕ → ℝ} {f g : ℕ → ℂ} (h : TwistComparison H i β f g)

include h in
theorem TwistComparison.error (hb : ∀ N, 0 ≤ β N) {M : ℝ} (hg : ∀ᶠ N in atTop, ‖g N‖ ≤ M)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ N in atTop, (g N).re ≤ (f N).re + ε := by
  letI := h.group
  letI := h.linear
  have ha := h.ap.read.difference (h.steps.ap 0)
  have large : (1:ℝ) ≤ H.P.L₁ := by linarith only [H.half_scale]
  have hp := h.steps.rows.recover (H.P.sites i 0) H.P.L₁ large hg h.flux.read
  filter_upwards [h.planes,ha.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact half_pos he)),
    hp.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact half_pos he))] with N q ea ep
  obtain ⟨u,hu,ht⟩ := q
  have hq := four_turns_compensated (w:=h.w N) (hb N) hu ht
  have hp' := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hq)
  have va := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ea)
  have vp := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ep)
  simp only [Complex.sub_re] at va vp
  linarith only [hp',va,vp]

#print axioms XuGap.SelectedSector.TwistComparison
#print axioms XuGap.SelectedSector.TwistComparison.error
end XuGap.SelectedSector
