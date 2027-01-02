import Su2Construction.Normalization
import XuGap.ActualU2APShiftPower

/-! Equal-sided tori, periodic links and the ordinary trace spin boundary in
every choice of time direction. This specifies the order of the two limits.
There is no claim of convergence of interacting Schwinger functions here. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1WilsonFrameU01 ActualU2APShiftPower ActualU2GaugeMass

theorem seam_product (d : Geometry) (x : Site d.n) (μ : Fin 4) (k : ℕ) :
    (∏ j ∈ Finset.range k, spinSeam (((advancePerm μ)^j) x) μ) = apPhase x μ k := by
  induction k with
  | zero => rw [apPhase_zero,Finset.range_zero,Finset.prod_empty]
  | succ k ih => rw [Finset.prod_range_succ,ih,apPhase_step d.lower]

theorem spin_boundary (d : Geometry) (μ : Fin 4) :
    (advancePerm (n := d.n) μ)^d.n = 1 ∧
    (∀ x : Site d.n, (∏ j ∈ Finset.range d.n, spinSeam (((advancePerm μ)^j) x) μ) = -1) ∧
    (shift (identityConfig d.n) μ)^d.n = -1 ∧ (-1:ℂ) ≠ 1 := by
  exact ⟨advancePow_n μ,fun x => (seam_product d x μ d.n).trans (apPhase_n x μ),
    identity_shift_ap_power d.lower μ, by norm_num⟩

theorem nonempty_mesh : ∃ d : ℕ → Geometry, Tendsto (fun k => (d k).n) atTop atTop := by
  refine ⟨fun k => ⟨2*(k+1),by omega,Nat.even_mul.mpr (Or.inl even_two)⟩,?_⟩
  exact tendsto_atTop_mono (f := id) (by intro k; change k ≤ 2*(k+1); omega) tendsto_id

theorem fixed_side (s : ℕ → ActualU1ResidualStage) (L : ℝ)
    (hL : ∀ j, ((s j).reference.geometry.n : ℝ) * (s j).reference.spacing = L)
    (hn : Tendsto (fun j => (s j).reference.geometry.n) atTop atTop)
    (hρ : Tendsto (fun j => (s j).rho) atTop (𝓝[>] 0)) :
    Tendsto (fun j => (s j).reference.spacing) atTop (𝓝[>] 0) ∧
    Tendsto (fun j => (s j).mass) atTop (𝓝[>] 0) ∧
    Tendsto (fun j => (s j).mass / (s j).reference.spacing) atTop (𝓝[>] 0) := by
  have ha : Tendsto (fun j => (s j).reference.spacing) atTop (𝓝 0) := by
    refine ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop L).congr' ?_
    filter_upwards with j
    change L / ((s j).reference.geometry.n : ℝ) = _
    rw [← hL j,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall fun j => (s j).reference.spacing_pos⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,?_⟩
  · simpa only [mul_zero] using ha.mul (tendsto_nhds_of_tendsto_nhdsWithin hρ)
  · exact (tendsto_nhdsWithin_iff.mp hρ).2.mono fun j hj => residual_mass_pos (s j) hj
  · simp only [residual_physical_mass]
    exact hρ

theorem iterated_sides (s : ℕ → ℕ → ActualU1ResidualStage) (L : ℕ → ℝ)
    (hL : ∀ i j, ((s i j).reference.geometry.n : ℝ) * (s i j).reference.spacing = L i)
    (hTop : Tendsto L atTop atTop)
    (hn : ∀ i, Tendsto (fun j => (s i j).reference.geometry.n) atTop atTop)
    (hρ : ∀ i, Tendsto (fun j => (s i j).rho) atTop (𝓝[>] 0)) :
    Tendsto (fun p : ℕ × ℕ => (s p.1 p.2).reference.spacing)
      (atTop.curry atTop) (𝓝[>] 0) ∧
    Tendsto (fun p : ℕ × ℕ => (s p.1 p.2).mass) (atTop.curry atTop) (𝓝[>] 0) ∧
    Tendsto (fun p : ℕ × ℕ => ((s p.1 p.2).reference.geometry.n : ℝ) *
      (s p.1 p.2).reference.spacing) (atTop.curry atTop) atTop := by
  have h := fun i => fixed_side (s i) (L i) (hL i) (hn i) (hρ i)
  refine ⟨?_,?_,?_⟩
  · exact Tendsto.curry (f := fun i j => (s i j).reference.spacing)
      (.of_forall fun i => (h i).1)
  · exact Tendsto.curry (f := fun i j => (s i j).mass)
      (.of_forall fun i => (h i).2.1)
  · refine tendsto_atTop.mpr fun b => eventually_curry_iff.mpr ?_
    filter_upwards [hTop.eventually (eventually_ge_atTop b)] with i hi
    exact .of_forall fun j => (hL i j).symm ▸ hi

end XuGap.Su2Construction
end
