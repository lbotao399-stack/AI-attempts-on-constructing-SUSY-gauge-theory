import D4Bridge.FieldPair

/-!
# From selected ultralimits to ordinary small energies

It suffices to obtain one ultralimit on each strictly increasing
selection of dyadic indices. A surviving lower bound would survive
every further selection. Passing to intermediate energies costs 32
by nesting the two outside cuts.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

def dyadicEnergy (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem dyadic_pos (n : ℕ) : 0 < dyadicEnergy n := by
  unfold dyadicEnergy
  positivity

theorem dyadic_le_one (n : ℕ) : dyadicEnergy n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem select_zero {d : ℕ → ℝ}
    (h : ∀ u : ℕ → ℕ, StrictMono u → ∃ U : Ultrafilter ℕ,
      Tendsto (fun i => d (u i)) (U : Filter ℕ) (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra bad
  have hf : ∃ᶠ n in atTop, ¬ dist (d n) 0 < ε := by
    intro hne
    exact bad (hne.mono fun _ hnn => not_not.mp hnn)
  obtain ⟨u,hu,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨U,hU⟩ := h u hu
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hU ε hε).exists
  exact hbad i hi

theorem dyadic_small {A : PointForm S.resolution.pieces}
    (h : Tendsto (fun n => ‖originOp A (dyadicEnergy n)‖ / dyadicEnergy n ^ 5)
      atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), ‖originOp A E‖ ≤ δ * E^5 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds
    (show (0:ℝ) < δ/32 by positivity)))
  filter_upwards [Ioc_mem_nhdsGT (dyadic_pos N)] with E hE
  have h₀ := hE.1
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one h₀
    (hE.2.trans (dyadic_le_one N)) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hl : N ≤ n := by
    by_contra! hlt
    exact (not_le.mpr hn) (hE.2.trans (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)))
  have hd : dyadicEnergy n ≤ 2 * E := by
    rw [pow_succ] at hn
    unfold dyadicEnergy
    linarith
  have ha := (div_le_iff₀ (pow_pos (dyadic_pos n) 5)).mp (hN n hl).le
  calc
    _ ≤ ‖originOp A (dyadicEnergy n)‖ := by
      rw [originOp,← physicalPoint_nested A hn' 0]
      exact compress_contracts (S.cut E) (originOp A (dyadicEnergy n)) (S.cut_band E).contraction
    _ ≤ δ/32 * dyadicEnergy n ^ 5 := ha
    _ ≤ δ/32 * (2 * E)^5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (dyadic_pos n).le hd _) (by positivity)
    _ = δ * E^5 := by ring

#print axioms XuGap.NativeSchwartz.dyadicEnergy
#print axioms XuGap.NativeSchwartz.dyadic_pos
#print axioms XuGap.NativeSchwartz.dyadic_le_one
#print axioms XuGap.NativeSchwartz.select_zero
#print axioms XuGap.NativeSchwartz.dyadic_small
end XuGap.NativeSchwartz
