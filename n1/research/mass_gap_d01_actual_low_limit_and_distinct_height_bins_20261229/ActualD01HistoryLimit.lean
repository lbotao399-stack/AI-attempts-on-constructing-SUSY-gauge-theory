import XuGap.ActualD01HistoryWindow
namespace XuGap.ActualD01HistoryLimit
noncomputable section
open scoped Matrix Topology
open Filter MeasureTheory ActualFiniteSU2OverlapU01
open ActualD01HistoryWindow
variable (stages:ActualU1FiniteStages)
variable (Ω:ℕ → Type*) [∀ N,MeasurableSpace (Ω N)]
variable (h:∀ N,HaarHistory (stages N) (Ω:=Ω N))
variable (f g:∀ N,Ω N → (stages N).slots → ℂ)
/-- At a fixed physical period d, the lattice spacing is literally d/n. -/
def physicalSpacing (d:ℝ) (r:ActualU1FiniteRegulator):ℝ:=d/(r.geometry.n:ℝ)
theorem physical_spacing_pos (d:ℝ) (hd:0<d) (r:ActualU1FiniteRegulator):
    0<physicalSpacing d r := by
  unfold physicalSpacing
  exact div_pos hd (by exact_mod_cast (show 0<r.geometry.n from lt_of_lt_of_le (by decide:0<2) r.geometry.lower))
/-- The actual undivided same-stage physical coefficient. Rows are supplied by the selected history. -/
def uncutSequence (N:ℕ):ℂ :=
  historyWord (stages N) (h N) 2 (fun ω=>![f N ω,g N ω])
def lowSequence (d b:ℝ) (N:ℕ):ℂ :=
  historyWord (stages N) (h N) 2 (lowRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))
def highSequence (d b:ℝ) (N:ℕ):ℂ :=
  historyWord (stages N) (h N) 2 (highRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))
variable {stages Ω h f g}
theorem actual_sequence_window_split (d b:ℝ)
    (hf:∀ N ω,f N ω ᵥ* chir=f N ω) (hg:∀ N ω,g N ω ᵥ* chir= -g N ω)
    (hl:∀ N,Integrable (historyDensity (stages N) (h N) 2
      (lowRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))) (h N).law)
    (hh:∀ N,Integrable (historyDensity (stages N) (h N) 2
      (highRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))) (h N).law)
    (N:ℕ):
    uncutSequence stages Ω h f g N=
      lowSequence stages Ω h f g d b N+highSequence stages Ω h f g d b N :=
  history_opposite_word_split (stages N) (h N) _ _ _ (hf N) (hg N) (hl N) (hh N)
/-- This connector is conditional on the actual uncut convergence and original high-tail theorem.
The conclusion is convergence of the low piece to the uncut value, not zero. -/
theorem actual_low_limit (d b:ℝ) (v:ℂ)
    (hf:∀ N ω,f N ω ᵥ* chir=f N ω) (hg:∀ N ω,g N ω ᵥ* chir= -g N ω)
    (hl:∀ N,Integrable (historyDensity (stages N) (h N) 2
      (lowRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))) (h N).law)
    (hh:∀ N,Integrable (historyDensity (stages N) (h N) 2
      (highRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))) (h N).law)
    (hFull:Tendsto (uncutSequence stages Ω h f g) atTop (nhds v))
    (hHigh:Tendsto (highSequence stages Ω h f g d b) atTop (nhds 0)):
    Tendsto (lowSequence stages Ω h f g d b) atTop (nhds v) := by
  have he:lowSequence stages Ω h f g d b=
      fun N=>uncutSequence stages Ω h f g N-highSequence stages Ω h f g d b N:=by
    funext N
    rw [actual_sequence_window_split d b hf hg hl hh]
    abel
  rw [he]
  simpa using hFull.sub hHigh
/-- If the actual full coefficient is nonzero, the two pieces cannot both disappear.
No absence of near-zero modes is inferred from the high-tail theorem. -/
theorem actual_low_limit_not_zero (d b:ℝ) (v:ℂ)
    (hv:v≠0)
    (hf:∀ N ω,f N ω ᵥ* chir=f N ω) (hg:∀ N ω,g N ω ᵥ* chir= -g N ω)
    (hl:∀ N,Integrable (historyDensity (stages N) (h N) 2
      (lowRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))) (h N).law)
    (hh:∀ N,Integrable (historyDensity (stages N) (h N) 2
      (highRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N))) (h N).law)
    (hFull:Tendsto (uncutSequence stages Ω h f g) atTop (nhds v))
    (hHigh:Tendsto (highSequence stages Ω h f g d b) atTop (nhds 0)):
    ¬Tendsto (lowSequence stages Ω h f g d b) atTop (nhds 0) := by
  intro hzero
  exact hv (tendsto_nhds_unique (actual_low_limit d b v hf hg hl hh hFull hHigh) hzero)
/-- Original low-window approximation error equals high magnitude pointwise, BEFORE
integrating the history and with the original vacuum normalization. This does not
assert small variation of the internal all-low spectral decomposition. -/
theorem actual_low_density_error (d b:ℝ)
    (hf:∀ N ω,f N ω ᵥ* chir=f N ω) (hg:∀ N ω,g N ω ᵥ* chir= -g N ω)
    (N:ℕ) (ω:Ω N):
    ‖historyDensity (stages N) (h N) 2 (fun x=>![f N x,g N x]) ω-
      historyDensity (stages N) (h N) 2
        (lowRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N)) ω‖=
    ‖historyDensity (stages N) (h N) 2
        (highRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N)) ω‖ := by
  rw [history_opposite_density_split (stages N) (h N) _ _ _ (hf N) (hg N) ω]
  congr 1
  abel
/-- An actual bound on the high absolute integral, uniform over a supplied family
of moving physical thresholds, transfers verbatim to the low approximation error.
The quantitative all-scale high bound remains an independent premise. -/
theorem actual_uniform_low_error (d:ℝ) (bmin:ℕ→ℝ) (ε:ℕ→ℝ)
    (hf:∀ N ω,f N ω ᵥ* chir=f N ω) (hg:∀ N ω,g N ω ᵥ* chir= -g N ω)
    (hHigh:∀ N b,bmin N≤b →
      (∫ ω,‖historyDensity (stages N) (h N) 2
        (highRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N)) ω‖ ∂(h N).law)≤ε N):
    ∀ N b,bmin N≤b →
      (∫ ω,‖historyDensity (stages N) (h N) 2 (fun x=>![f N x,g N x]) ω-
        historyDensity (stages N) (h N) 2
          (lowRows (stages N) (h N) (physicalSpacing d (stages N)*b) (f N) (g N)) ω‖ ∂(h N).law)≤ε N := by
  intro N b hb
  exact (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall
    (actual_low_density_error d b hf hg N)))).trans (hHigh N b hb)
#print axioms actual_low_density_error
#print axioms actual_uniform_low_error
#print axioms physical_spacing_pos
#print axioms actual_sequence_window_split
#print axioms actual_low_limit
#print axioms actual_low_limit_not_zero
end
end XuGap.ActualD01HistoryLimit
