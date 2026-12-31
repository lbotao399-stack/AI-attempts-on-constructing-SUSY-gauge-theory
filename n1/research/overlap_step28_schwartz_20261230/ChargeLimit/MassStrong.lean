import ChargeLimit.MassOptimal
import ChargeLimit.LatticeLinear

/-! Uniform on bounded subsets of the joint test space, including
the full diagonal, without a restriction to decomposable tests. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Cubes

theorem correlation {a K : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (β : ℝ)
    (hc : IsCutoff c) (Z : MatrixZ) (l : Fin k → Paper.Field)
    {f : 𝓢(Points k,ℂ)} (hf : Controls (degree k) 0 f K) :
    ‖latticeCorrelation (N:=N) a β c Z l f‖ ≤
      (3^degree k * K * optimal N β c Z l) * mass k := by
  have he := step_bound ha ha' hf (optimal_nonneg N β hc Z l) (labels β hc Z l)
  simp only [Cubes.sum,← mul_assoc] at he
  exact he

def estimate (L : Regulators) (l : Fin k → Paper.Field) (r : ℕ) :=
  optimal (L.N r) (L.β r) L.c (L.Z r) l

variable {L : Regulators}

theorem uniform (hl : L.Scaling) (l : Fin k → Paper.Field)
    {S : Set 𝓢(Points k,ℂ)} (hS : Bornology.IsVonNBounded ℂ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in atTop, ∀ f ∈ S, ‖L.functional l r f‖ ≤ C * estimate L l r := by
  obtain ⟨K,hk,hf⟩ := bounded_controls hS (degree k) 0
  refine ⟨3^degree k * K * mass k,mul_nonneg (by positivity) (mass_nonneg _),?_⟩
  filter_upwards [hl.spacing.eventually (gt_mem_nhds zero_lt_one)] with r hr
  intro f he
  have e := correlation (N:=L.N r) (hl.positive r) hr.le (L.β r) hl.cutoff (L.Z r) l (hf f he)
  exact e.trans_eq (by unfold estimate; ring)

theorem vanishes (hl : L.Scaling) {l : Fin k → Paper.Field}
    (h : Tendsto (estimate L l) atTop (𝓝 0)) : Tendsto (L.functional l) atTop (𝓝 0) := by
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℂ) ℂ
    {S : Set 𝓢(Points k,ℂ) | Bornology.IsVonNBounded ℂ S}).mpr
  intro S hS
  obtain ⟨C,_,he⟩ := uniform hl l hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := h.const_mul C
  rw [mul_zero] at ht
  filter_upwards [he,ht.eventually (gt_mem_nhds hε)] with r hr hs
  intro f hf
  change dist (0:ℂ) (L.functional l r f) < ε
  rw [dist_zero_left]
  exact (hr f hf).trans_lt hs

end ChargeLimit.MassBound
