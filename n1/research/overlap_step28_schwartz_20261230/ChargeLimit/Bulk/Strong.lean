import ChargeLimit.Bulk.Test
import ChargeLimit.PressureGrowth

/-! The error is small in the strong dual, uniformly on every bounded family of tests, without restricting the time ordering. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}

def price (L : Regulators) (q : ℕ → ℝ) (l : Fin k → Paper.Field) (n : ℕ) :=
  Real.exp (-q n) * Minor.total (L.Z n) l

theorem uniform (hl : L.Scaling) (H : Estimates L.c) (q : ℕ → ℝ)
    (l : Fin k → Paper.Field) {S : Set 𝓢(Points k,ℂ)} (hS : Bornology.IsVonNBounded ℂ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ f ∈ S,
      ‖L.functional l n f - restricted (L:=L) H q l n f‖ ≤ C * price L q l n := by
  obtain ⟨K,hk,hf⟩ := bounded_controls hS (degree k) 0
  refine ⟨3^degree k * K * mass k,mul_nonneg (by positivity) (mass_nonneg _),?_⟩
  filter_upwards [hl.spacing.eventually (gt_mem_nhds zero_lt_one),
    hl.coupling.eventually (eventually_ge_atTop (2*H.threshold))] with n ha hb
  intro f he
  have h := joint H hl.cutoff hb (hl.positive n) ha.le (q n) (L.Z n) l (hf f he) (L.N n)
  exact h.trans_eq (by rw [price,mul_right_comm])

theorem strong (hl : L.Scaling) (H : Estimates L.c) (q : ℕ → ℝ)
    (l : Fin k → Paper.Field) (ht : Tendsto (price L q l) atTop (𝓝 0)) :
    Tendsto (fun n => L.functional l n - restricted (L:=L) H q l n) atTop (𝓝 0) := by
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℂ) ℂ
    {S : Set 𝓢(Points k,ℂ) | Bornology.IsVonNBounded ℂ S}).mpr
  intro S hS
  obtain ⟨C,_,he⟩ := uniform hl H q l hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hh := ht.const_mul C
  rw [mul_zero] at hh
  filter_upwards [he,hh.eventually (gt_mem_nhds hε)] with n hn hs
  intro f hf
  change dist (0:ℂ) (L.functional l n f - restricted (L:=L) H q l n f) < ε
  rw [dist_zero_left]
  exact (hn f hf).trans_lt hs

end ChargeLimit.Bulk
