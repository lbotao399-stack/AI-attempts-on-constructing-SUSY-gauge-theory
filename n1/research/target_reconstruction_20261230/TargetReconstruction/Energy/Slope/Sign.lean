import TargetReconstruction.Energy.Slope.Cost

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Sign.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The sign hypothesis is uniform in every cutoff subsequence at
a fixed bound for the deficit. Exploit that order of quantifiers. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


theorem priced {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    {f h : ℝ → ℝ} {δ B : ℝ} (p : 0 < δ) (a : IntegrableOn f I) (b : IntegrableOn h I)
    (c : (∫ x in I, h x) ≤ B)
    (d : ∀ᵐ x ∂volume.restrict I, f x ≤ δ + δ * h x) :
    (∫ x in I, f x) ≤ δ * (volume.real I + B) := by
  have z : Integrable (fun _ : ℝ => δ) (volume.restrict I) := integrable_const _
  refine (integral_mono_ae a (z.add (b.const_mul δ)) d).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add z (b.const_mul δ), setIntegral_const, smul_eq_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left c p.le]

theorem small_limits (g : Facts X) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {c D P d}, StrictMono c → Raw X c D P d →
      (∫ x in Icc X.lo X.hi, clip (-velocity X D P d i x)) < ε := by
  obtain ⟨θ,t,C,hC,m⟩ := moment g
  obtain ⟨a,r,b,u,A⟩ := rates g
  let B := 4 * Real.pi ^ 2 / 3 * b
  have bp : 0 < B := by unfold B; positivity
  let M := volume.real (Icc X.lo X.hi) + C.toReal
  have mp : 0 < M + 1 := by unfold M; positivity
  let δ := ε / (M + 1)
  have dp : 0 < δ := div_pos p mp
  have e : δ * M < ε := by
    rw [show ε = δ * (M + 1) from (div_mul_cancel₀ ε mp.ne').symm]
    exact mul_lt_mul_of_pos_left (lt_add_one _) dp
  filter_upwards [g.sign (-Real.log δ / θ) (δ/B) (div_pos dp bp)] with i hi
  intro c D P d hc s
  obtain ⟨b₀,b₁⟩ := expense g s hC m i
  apply lt_of_le_of_lt _ e
  refine priced dp (lower_clip g s hc i).1 b₀ b₁ ?_
  filter_upwards [almost_at g s hc i] with x hx
  obtain ⟨f,k⟩ := factor_bounds g r A s i (Ioo_subset_Icc_self hx.1) hx.2.1.pos hx.2.2
  exact stop_loss t dp bp (le_trans (by positivity) f) k
    (hi x hx.1 c hc _ _ _ hx.2.1)

end SlopeSelection
