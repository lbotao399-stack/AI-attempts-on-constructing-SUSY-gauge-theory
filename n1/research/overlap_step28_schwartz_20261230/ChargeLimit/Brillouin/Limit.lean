import ChargeLimit.Brillouin.Law

/-! Joint volume, coupling and comparison-mass limits, including controlled approaches to the massless edge. -/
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

theorem continuous (hm : m ∈ Icc (0:ℝ) 1) (hu : ∀ᶠ i in l, u i ∈ Icc (0:ℝ) 1)
    (ht : Tendsto u l (𝓝 m)) : Tendsto (fun i => pressure (u i)) l (𝓝 (pressure m)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := ((ht.pow 2).sub_const (m^2)).abs.const_mul cost
  rw [sub_self,abs_zero,mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hu] with i hi
  rw [Real.norm_eq_abs]
  exact continuity_bound hi hm

theorem moving (hc : IsCutoff c) (hb : Tendsto b l atTop)
    (hm : m ∈ Icc (0:ℝ) 1) (hu : ∀ᶠ i in l, u i ∈ Ioc (0:ℝ) 1)
    (ht : Tendsto u l (𝓝 m)) (hs : Tendsto (fun i => tax (u i) * mesh (n i) (b i)) l (𝓝 0)) :
    Tendsto (fun i => intensive (n i) (b i) c (u i)) l (𝓝 (pressure m)) := by
  obtain ⟨H⟩ := comparison hc
  have hh := hs.const_mul H.K
  rw [mul_zero] at hh
  have he : Tendsto (fun i => intensive (n i) (b i) c (u i)-pressure (u i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hb.eventually (eventually_ge_atTop H.threshold),hu] with i hi hv
    rw [Real.norm_eq_abs]
    exact (H.absolute hi hv).trans_eq (mul_left_comm _ _ _)
  have hl := continuous hm (hu.mono fun _ h => ⟨h.1.le,h.2⟩) ht
  simpa only [sub_add_cancel,zero_add] using he.add hl

theorem fixed (hc : IsCutoff c) (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hm : m ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun i => intensive (n i) (b i) c m) l (𝓝 (pressure m)) := by
  refine moving hc hb ⟨hm.1.le,hm.2⟩ (Eventually.of_forall fun _ => hm) tendsto_const_nhds ?_
  simpa only [mul_zero] using (FlatPressure.mesh_limit hn hb).const_mul (tax m)

end ChargeLimit.Brillouin
