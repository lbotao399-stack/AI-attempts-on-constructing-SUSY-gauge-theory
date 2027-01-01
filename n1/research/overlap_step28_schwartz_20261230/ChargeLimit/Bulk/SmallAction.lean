import ChargeLimit.Bulk.Action
import ChargeLimit.Bulk.Criterion

/-! Every scaling path has vanishing mean action density. Under subexponential mixing the restricted support itself has vanishing action density. -/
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
variable {w : ℕ → ℝ}

theorem cold_limit (hl : L.Scaling) :
    Tendsto (fun n => mean (N:=L.N n) (L.β n) L.c action / volumeStep L n) atTop (𝓝 0) := by
  obtain ⟨H⟩ := pressure hl.cutoff
  have ht := hl.coupling.eventually (eventually_ge_atTop (2*H.threshold))
  refine squeeze_zero' ?_ ?_ ((envelope_limit H).comp hl.coupling)
  · exact ht.mono fun n hn => (action_bound H (L.N n) hl.cutoff hn).1
  exact ht.mono fun n hn => (action_bound H (L.N n) hl.cutoff hn).2.trans
    (scale_le H _ (H.large.trans (half_beta H hn).2.2))

theorem small_support (hl : L.Scaling) (H : Estimates L.c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U ∈ (outside H (L.N n) (L.β n) (volumeStep L n))ᶜ,
      action U / volumeStep L n < ε := by
  filter_upwards [hl.coupling.eventually (eventually_ge_atTop 1),
    ((envelope_limit H).comp hl.coupling).eventually (gt_mem_nhds he)] with n hn ht
  intro U hu
  exact ((support H (zero_lt_one.trans_le hn) hu).trans (scale_le H _ hn)).trans_lt ht

theorem standard_limit (hl : L.Scaling) (hz : Subexponential L) (H : Estimates L.c)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (u : ℂ) :
    Tendsto (fun n => L.functional l n f) atTop (𝓝 u) ↔
      Tendsto (normalized (L:=L) H (volumeStep L) l f) atTop (𝓝 u) :=
  equivalence hl H (standard hl hz) l f u

end ChargeLimit.Bulk
