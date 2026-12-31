import TargetReconstruction.Energy.Slope.Limits
import TargetReconstruction.Energy.Slope.Blend

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Almost.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The zeros of the two limits are removed only after fixing the
cutoff subsequence. The twist estimate is used only after this limit. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}

theorem retains_real {U : ℕ → ℂ} {u : ℂ} (lim : Tendsto U atTop (𝓝 u))
    (im : ∀ j, (U j).im = 0) : u.im = 0 :=
  tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp lim)
    (tendsto_const_nhds.congr fun j => (im j).symm)

theorem good_set (g : Facts X) (s : Raw X c D P d) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi),
      x ∈ Ioo X.lo X.hi ∧ D i 0 x ≠ 0 ∧ P i 0 x ≠ 0 := by
  obtain ⟨A,hA⟩ := g.point
  obtain ⟨B,hB⟩ := g.magnetic
  obtain ⟨y,hy,p⟩ := retain_point g (raw_F s i) (s.holo i 0).1 (fun j => hA i (c j))
  obtain ⟨z,hz,q⟩ := retain_point g (raw_P s i) (s.holo i 0).2.1
    (A := Real.exp (-(B * X.V i))) (fun j => by
      obtain ⟨t,b,e⟩ := hB i (c j)
      exact ⟨t,to_abs g b,e⟩)
  have fd := finite_zeros (s.holo i 0).1 (fun _ h => inside g h)
    (to_ball g hy) (norm_pos_iff.mp ((Real.exp_pos _).trans_le p))
  have fp := finite_zeros (s.holo i 0).2.1 (fun _ h => inside g h)
    (to_ball g hz) (norm_pos_iff.mp ((Real.exp_pos _).trans_le q))
  have f := (((fd.union fp).union (finite_singleton X.lo)).union
    (finite_singleton X.hi)).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr f)]
    with x hx hn
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hn
  exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1.2),lt_of_le_of_ne hx.2 hn.2⟩,
    fun e => hn.1.1.1 ⟨hx,e⟩, fun e => hn.1.1.2 ⟨hx,e⟩⟩

theorem real_limit {U : ℕ → ℂ} {u : ℂ} (lim : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun j => (U j).re) atTop (𝓝 u.re) :=
  (Complex.continuous_re.tendsto _).comp lim

theorem limits_real (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c)
    (i : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) (n : D i 0 x ≠ 0) (m : P i 0 x ≠ 0) :
    0 < (D i 0 x).re ∧ 0 < (P i 0 x).re ∧ (P i 0 x).re ≤ (D i 0 x).re ∧
    ‖D i 0 x‖ = (D i 0 x).re := by
  have a := (raw_F s i).tendsto_at (inside g hx)
  have b := (raw_P s i).tendsto_at (inside g hx)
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

end SlopeSelection
