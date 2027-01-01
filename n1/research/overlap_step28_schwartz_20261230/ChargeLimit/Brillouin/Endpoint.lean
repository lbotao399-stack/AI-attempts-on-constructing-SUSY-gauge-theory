import ChargeLimit.Brillouin.Limit

/-! Consequences for regulator removal and the unregulated vacuum loss. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open FlatPressure (mesh root excess)
open FlatDet (tax)
open Minor (bosonic fermionic)
open MassBound (partition)
variable {β : ℝ} {c : SU2 → ℝ}
variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {u b : ι → ℝ}

theorem lower_loss (hc : IsCutoff c) (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hb : Tendsto b l atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, -pressure 0 - ε ≤
      (Real.log (bosonic (n i) (b i) c) - Real.log (fermionic (n i) (b i) c)) / count (n i) := by
  obtain ⟨H⟩ := comparison hc
  have h := (FlatPressure.mesh_limit hn hb).const_mul H.K
  rw [mul_zero] at h
  filter_upwards [hb.eventually (eventually_ge_atTop H.threshold),
    h.eventually (gt_mem_nhds he)] with i hi hv
  exact (sub_le_sub_left (le_of_lt hv) _).trans (massless H hc _ hi)

theorem iterated [l.NeBot] (hc : IsCutoff c)
    (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun m => limUnder l fun i => intensive (n i) (b i) c m)
      (𝓝[>] 0) (𝓝 (pressure 0)) := by
  have hh : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hh' := continuous (m:=0) ⟨le_rfl,zero_le_one⟩
    (u:=id) (hh.mono fun u h => ⟨h.1.le,h.2⟩) nhdsWithin_le_nhds
  exact hh'.congr' (hh.mono fun m h => (fixed hc hn hb h).limUnder_eq.symm)

end ChargeLimit.Brillouin
