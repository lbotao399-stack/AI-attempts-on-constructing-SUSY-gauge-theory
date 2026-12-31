import TargetReconstruction.Energy.Real.Reading
import TargetReconstruction.Energy.Real.Diagonal
import TargetReconstruction.Energy.Slope.Values

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Values.lean` (#2558, Guo Shaoyang).

 Separate the two normalized readings and the observable energy from the bare-rate multiplier. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

structure Seen (X : Model) (x : ℝ) (i : ℕ) (c : ℕ → ℕ) (H r p : ℝ) : Prop where
  pos : 0 < r
  upper : r ≤ 1
  vacuum : Tendsto (fun j => (X.F i (c j) x).re) atTop (𝓝 (Real.exp (-(X.V i * H))))
  ratio : Tendsto (fun j => X.rat i (c j) x) atTop (𝓝 r)
  sensed : Tendsto (fun j => RealSlopes.sensed X i (c j) x) atTop (𝓝 p)

theorem seen_of_regular (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c)
    (i : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) (hD : D i 0 x ≠ 0) (hP : P i 0 x ≠ 0) :
    Seen X x i c (deficit X D i x) (share D P i x) (reading X D P 1 i x) := by
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨p,q,u,n⟩ := real_limits_real g s hc i hx' hD hP
  have t := real_limit ((real_F s i).tendsto_at (real_inside g hx'))
  have a := real_limit ((real_P s i).tendsto_at (real_inside g hx'))
  refine ⟨div_pos q p,(div_le_one p).2 u,?_,?_,sensed_limit g s i hx p.ne' q.ne'⟩
  · have b := (real_vpos g i).ne'
    rw [deficit, mul_neg, neg_neg, mul_div_cancel₀ _ b, Real.exp_log (norm_pos_iff.mpr hD), n]
    exact t
  · exact (a.div t p.ne').congr fun j => (g.ratio i (c j) x hx').symm

theorem seen_ae (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi), x ∈ Ioo X.lo X.hi ∧
      Seen X x i c (deficit X D i x) (share D P i x) (reading X D P 1 i x) := by
  filter_upwards [real_good_set g s i] with x hx
  exact ⟨hx.1, seen_of_regular g s hc i hx.1 hx.2.1 hx.2.2⟩

theorem actual_limits {a b : ℝ} (ha : 0 < a) (band : RealBand X a b)
    {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) {H r p : ℕ → ℝ}
    (atX : ∀ i, Seen X x i c (H i) (r i) (p i)) :
    ∃ (c' : ℕ → ℕ) (v : ℕ → ℝ), StrictMono c' ∧
      ∀ i, v i ∈ Icc a b ∧ X.At x i (c ∘ c') (H i) (r i) (p i / v i) ∧ r i ≤ 1 := by
  obtain ⟨z,v,hz,t⟩ := converge_band ha band hx (c := c) (p := p) fun i => (atX i).sensed
  refine ⟨z,v,hz,fun i => ⟨(t i).1,⟨(atX i).pos,?_,?_,(t i).2⟩,(atX i).upper⟩⟩
  · exact (atX i).vacuum.comp hz.tendsto_atTop
  · exact (atX i).ratio.comp hz.tendsto_atTop

end RealSlopes
