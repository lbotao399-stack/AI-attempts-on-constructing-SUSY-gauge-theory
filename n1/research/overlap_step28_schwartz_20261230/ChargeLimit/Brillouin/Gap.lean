import ChargeLimit.Brillouin.Quadrature
import ChargeLimit.MassPressure

/-! The intensive reference limit has a strictly positive gap per unit change of squared mass, including the zero endpoint. -/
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
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}

lemma finite_gap (cut : Paper.Lattice N) (hn : 3 ≤ N.val) (hr : 0 ≤ r) (h : r ≤ m) (hm : m ≤ 1) :
    finite cut r + 3/98*(m^2-r^2) ≤ finite cut m := by
  have hp := FlatDet.reference_pos cut hr (h.trans hm)
  have he : reference cut r * Real.exp ((m^2-r^2) * Pressure.rate N) ≤ reference cut m :=
    MassBound.vacuum_gap cut _ trivial_regular hn hr h hm
  have hh := Real.log_le_log (mul_pos hp (Real.exp_pos _)) he
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  rw [finite,finite,le_div_iff₀ (Bulk.Vpos _),add_mul,div_mul_cancel₀ _ (Bulk.Vpos N).ne']
  rw [Pressure.rate] at hh
  rw [count,Nat.cast_pow]
  linarith only [hh]

lemma limit (hm : m ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N : ℕ+ => finite (opposite N) m) atTop (𝓝 (pressure m)) := by
  have hh := finite_limit (n:=id) (u:=fun _ => m) (fun N => opposite N)
      FiniteScreen.real_top (Eventually.of_forall fun _ => hm)
  simpa only [id_eq,sub_add_cancel,zero_add] using hh.add_const (pressure m)

theorem gap (hr : 0 ≤ r) (h : r ≤ m) (hm : m ≤ 1) :
    pressure r + 3/98*(m^2-r^2) ≤ pressure m := by
  refine le_of_tendsto_of_tendsto ((limit ⟨hr,h.trans hm⟩).add_const _)
    (limit ⟨hr.trans h,hm⟩) ?_
  filter_upwards [FiniteScreen.eventually_four] with N hn using
    finite_gap _ (by omega) hr h hm

theorem one : pressure 1 = 0 := by
  simp [pressure,mode,value,MassBound.factor]

theorem negative (hm : m ∈ Ico (0:ℝ) 1) : pressure m < 0 := by
  have hh := gap hm.1 hm.2.le le_rfl
  rw [one] at hh
  nlinarith only [hh,hm.1,hm.2]

end ChargeLimit.Brillouin
