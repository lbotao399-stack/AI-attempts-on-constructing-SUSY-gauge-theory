import ChargeLimit.Brillouin.Intensive

/-! The free integral gives the leading intensive pressure at positive mass and a one-sided estimate at zero mass. -/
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

theorem comparison (hc : IsCutoff c) : Nonempty (Comparison c) := by
  obtain ⟨H⟩ := FlatPressure.comparison hc
  obtain ⟨C,hc,h⟩ := uniform
  refine ⟨⟨H.threshold,H.large,H.K+C,add_pos H.pos hc,?_,?_⟩⟩
  · intro N β m hb hm
    have hh := mesh_le N (zero_lt_one.trans_le (H.large.trans hb))
    rw [identity,add_mul]
    exact add_le_add (H.upper hb hm) ((le_abs_self _).trans
      ((h (opposite N) hm).trans (mul_le_mul_of_nonneg_left hh hc.le)))
  intro N β m hb hm
  have hh := mesh_le N (zero_lt_one.trans_le (H.large.trans hb))
  have hs := (h (opposite N) ⟨hm.1.le,hm.2⟩).trans (mul_le_mul_of_nonneg_left hh hc.le)
  have ht : 1 ≤ tax m := (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity))
  rw [identity,add_mul,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (H.bound _ hb hm)
    (hs.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hs) ht)))

theorem massless (H : Comparison c) (hc : IsCutoff c) (N : ℕ+) (hb : H.threshold ≤ β) :
    -pressure 0 - H.K * mesh N β ≤
      (Real.log (bosonic N β c) - Real.log (fermionic N β c)) / count N := by
  have he := H.upper (N:=N) hb (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [intensive,MassBound.partition_zero _ _ hc] at he
  rw [sub_div] at he ⊢
  linarith only [he]

end ChargeLimit.Brillouin
