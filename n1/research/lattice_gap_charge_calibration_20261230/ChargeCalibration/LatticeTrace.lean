import ChargeCalibration.Measurements
import ChargeCalibration.Contact

namespace ChargeCalibration
open Filter Topology LatticeGap

/-- Test the very same stress polynomial on both grids, including
the cutoff-dependent subtractions. The ratio is still at the cutoff. -/
noncomputable def stressDifference (tr : Trajectory) (i N : ℕ) (Q : Raw) :=
  readField (lawP (tr.size i N)) (tr.a N) (tr.β i N) Q -
    rat tr i N * readField (lawA (tr.size i N)) (tr.a N) (tr.β i N) Q

theorem diagonal_sum (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) (t : Stencil) :
    (measurements fam δ i N t).θP - rat (fam.tr δ) i N * (measurements fam δ i N t).θA =
      ∑ μ, stressDifference (fam.tr δ) i N (t.T μ μ) := by
  simp only [measurements, finiteRows, traceReading, read_diagonal, Finset.mul_sum,
    Finset.sum_sub_distrib, stressDifference]

/-- Sufficient physical input. The cutoff-indexed stencils have
dimension at most four. Their diagonal differences have specified
limits. Both residuals are integrals of the actual remainder words. -/
structure LatticeTrace (fam : CouplingFamily) (δ : ℝ) (i : ℕ) (k : ℕ → ℕ) (Θ : Stress) where
  stencil : ℕ → Stencil
  matching : Tendsto (fun l => (stencil l).x + slopeFactor * speed fam δ i (k l)) atTop (𝓝 0)
  negligibleA : Tendsto (fun l => (measurements fam δ i (k l) (stencil l)).errA) atTop (𝓝 0)
  negligibleP : Tendsto (fun l => (measurements fam δ i (k l) (stencil l)).errP) atTop (𝓝 0)
  diagonal : ∀ μ, Tendsto (fun l =>
    stressDifference (fam.tr δ) i (k l) ((stencil l).T μ μ)) atTop (𝓝 (Θ μ μ).re)

theorem trace_of_lattice {fam : CouplingFamily} {δ : ℝ} {i : ℕ} {k : ℕ → ℕ} {Θ : Stress}
    (h : LatticeTrace fam δ i k Θ) :
    Nonempty (TraceInput fam δ i k (stressTrace Θ)) := by
  refine ⟨fun l => measurements fam δ i (k l) (h.stencil l),
    Eventually.of_forall (fun l => measure_both _ _ _ _ _),
    h.matching, h.negligibleA, h.negligibleP, ?_⟩
  simp only [diagonal_sum, stressTrace]
  exact tendsto_finset_sum _ fun μ _ => h.diagonal μ

end ChargeCalibration

#print axioms ChargeCalibration.diagonal_sum
#print axioms ChargeCalibration.trace_of_lattice
