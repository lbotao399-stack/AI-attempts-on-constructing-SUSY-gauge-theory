import TargetReconstruction.Energy.Slope.Almost
import Recon.Proof.EnergyLimit

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Rate.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 A common positive lower bound and a common upper bound on the coupling slopes.
The one-sided slope argument is from Recon.FamLim.rate_le. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


open Recon.FamLim

theorem slope_floor (g : Facts X) {a : ℝ} (h : ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → a * (y - x) ≤ (X.b i N y).re - (X.b i N x).re)
    (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : a ≤ (deriv (X.b i N) x).re := by
  obtain ⟨C, hC⟩ := g.coupling
  have hd := (deriv_re (hC i N).1 (inside g hx)).hasDerivWithinAt (s := Icc X.lo X.hi)
  have nb : (𝓝[Icc X.lo X.hi \ {x}] x).NeBot := by
    have := (isPreconnected_Icc.preperfect_of_nontrivial ⟨X.lo, left_mem_Icc.2 (ordered g).le, X.hi, right_mem_Icc.2 (ordered g).le, (ordered g).ne⟩) x hx
    rwa [AccPt, ← nhdsWithin_inter', inter_comm, ← diff_eq] at this
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hy.2 with l | l
  · rw [← neg_div_neg_eq, neg_sub, neg_sub, le_div_iff₀ (sub_pos.2 l)]
    exact h i N y hy.1 x hx l.le
  · rw [le_div_iff₀ (sub_pos.2 l)]
    exact h i N x hx y hy.1 l.le

def Band (X : Model) (a b : ℝ) : Prop :=
  ∀ i N, ∀ x ∈ Icc X.lo X.hi, a ≤ (deriv (X.b i N) x).re ∧ (deriv (X.b i N) x).re ≤ b

theorem rates (g : Facts X) : ∃ a > 0, ∃ b > 0, Band X a b := by
  obtain ⟨C,hC⟩ := g.coupling
  obtain ⟨a,ha,B,hB⟩ := g.rate
  refine ⟨a,ha,max 1 C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro i N x hx
  exact ⟨slope_floor g (fun r k z hz y hy h => (hB r k z hz y hy h).1) i N hx,
    (Complex.re_le_norm _).trans (((hC i N).2 _ (inside g hx)).trans (le_max_right ..))⟩

theorem band_limit (g : Facts X) {a b : ℝ} (A : Band X a b) (s : Raw X c D P d)
    (i : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : a ≤ (d i 0 x).re ∧ (d i 0 x).re ≤ b := by
  have t := real_limit ((raw_b s i).tendsto_at (inside g hx))
  exact ⟨ge_of_tendsto' t fun j => (A i (c j) x hx).1,
    le_of_tendsto' t fun j => (A i (c j) x hx).2⟩

end SlopeSelection
