import TargetReconstruction.Energy.Real.Moments
import TargetReconstruction.Energy.Slope.Almost

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Regular.lean` (#2558, Guo Shaoyang).

 At almost every real point both limiting readings are positive. The twist comparison is applied at fixed points. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

theorem real_good_set (g : RealData X) (s : PairLimit X c D P) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi),
      x ∈ Ioo X.lo X.hi ∧ D i 0 x ≠ 0 ∧ P i 0 x ≠ 0 := by
  obtain ⟨A,hA⟩ := g.point
  obtain ⟨B,hB⟩ := g.magnetic
  obtain ⟨y,hy,p⟩ := real_retain_point g (real_F s i) (s.holo i 0).1 (fun j => hA i (c j))
  obtain ⟨z,hz,q⟩ := real_retain_point g (real_P s i) (s.holo i 0).2
    (A := Real.exp (-(B * X.V i))) (fun j => by
      obtain ⟨t,b,e⟩ := hB i (c j)
      exact ⟨t,real_to_abs g b,e⟩)
  have fd := finite_zeros (s.holo i 0).1 (fun _ h => real_inside g h)
    (real_to_ball g hy) (norm_pos_iff.mp ((Real.exp_pos _).trans_le p))
  have fp := finite_zeros (s.holo i 0).2 (fun _ h => real_inside g h)
    (real_to_ball g hz) (norm_pos_iff.mp ((Real.exp_pos _).trans_le q))
  have f := (((fd.union fp).union (finite_singleton X.lo)).union
    (finite_singleton X.hi)).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr f)]
    with x hx hn
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hn
  exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1.2),lt_of_le_of_ne hx.2 hn.2⟩,
    fun e => hn.1.1.1 ⟨hx,e⟩, fun e => hn.1.1.2 ⟨hx,e⟩⟩

theorem real_limits_real (g : RealData X) (s : PairLimit X c D P) (hc : StrictMono c)
    (i : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) (n : D i 0 x ≠ 0) (m : P i 0 x ≠ 0) :
    0 < (D i 0 x).re ∧ 0 < (P i 0 x).re ∧ (P i 0 x).re ≤ (D i 0 x).re ∧
    ‖D i 0 x‖ = (D i 0 x).re := by
  have a := (real_F s i).tendsto_at (real_inside g hx)
  have b := (real_P s i).tendsto_at (real_inside g hx)
  have d₀ := retains_real a fun j => (g.real i (c j) _ hx).1
  have p₀ := retains_real b fun j => (g.real i (c j) _ hx).2.2.1
  have dn := norm_real_pos d₀ (ge_of_tendsto' (real_limit a)
    (fun j => (g.real i (c j) _ hx).2.1.le))
  have pn := norm_real_pos p₀ (ge_of_tendsto' (real_limit b)
    (fun j => (g.real i (c j) _ hx).2.2.2.1))
  refine ⟨dn ▸ norm_pos_iff.mpr n, pn ▸ norm_pos_iff.mpr m, ?_,dn⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  exact le_of_tendsto_of_tendsto (real_limit b) ((real_limit a).add_const ε)
    (hc.tendsto_atTop.eventually (g.twist i x hx ε he))

end RealSlopes
