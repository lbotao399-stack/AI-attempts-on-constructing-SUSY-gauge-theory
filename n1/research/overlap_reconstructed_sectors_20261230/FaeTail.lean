import FaeClaim

/-!
# A uniform bound on the exception to infinitely many bounded deficits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeDag.Energy

variable {fam : CouplingFamily} {B : Boxes fam}

def misses (B : Boxes fam) (q : ℕ → ℕ) (A : ℝ) : Set ℝ :=
  {δ | ¬ ∃ᶠ i in atTop, B.H (q i) δ ≤ A}

theorem misses_bound (m : ∀ i, AEMeasurable (B.H i) (volume.restrict fam.I))
    {θ : ℝ} (hθ : 0 < θ) {C : ℝ≥0∞}
    (rare : ∀ i, ∫⁻ δ in fam.I, ENNReal.ofReal (Real.exp (θ * B.H i δ)) ≤ C)
    (q : ℕ → ℕ) (A : ℝ) :
    ENNReal.ofReal (Real.exp (θ * A)) * (volume.restrict fam.I) (misses B q A) ≤ C := by
  let u (n : ℕ) := {δ | ∀ i ≥ n, A < B.H (q i) δ}
  have v : Monotone u := fun _ _ h _ a i hi => a i (h.trans hi)
  have sub : misses B q A ⊆ ⋃ n, u n := by
    intro δ h
    have b : ∀ᶠ i in atTop, A < B.H (q i) δ := by
      change ¬ ¬ (∀ᶠ i in atTop, ¬ B.H (q i) δ ≤ A) at h
      exact (not_not.mp h).mono fun _ hi => lt_of_not_ge hi
    obtain ⟨n,t⟩ := eventually_atTop.1 b
    exact mem_iUnion.mpr ⟨n,t⟩
  refine (mul_le_mul' le_rfl (measure_mono sub)).trans ?_
  rw [v.measure_iUnion,ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  let f (δ : ℝ) := ENNReal.ofReal (Real.exp (θ * B.H (q n) δ))
  have a : AEMeasurable f (volume.restrict fam.I) :=
    (Real.measurable_exp.comp_aemeasurable ((m (q n)).const_mul θ)).ennreal_ofReal
  refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ a (ENNReal.ofReal (Real.exp (θ * A)))).trans (rare (q n)))
  refine mul_le_mul' le_rfl (measure_mono ?_)
  intro δ h
  exact ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h n le_rfl).le hθ.le))

theorem many_bounded (l : LargeDeficits B) (q : ℕ → ℕ) :
    ∀ᵐ δ ∂volume.restrict fam.I, ∃ A, ∃ᶠ i in atTop, B.H (q i) δ ≤ A := by
  obtain ⟨θ,hθ,C,hC,r⟩ := l.rare
  rw [ae_iff]
  by_contra h
  obtain ⟨n,t⟩ := ENNReal.exists_nat_mul_gt h hC
  apply (not_le_of_gt t)
  refine le_trans ?_ (misses_bound l.meas hθ r q (n / θ))
  refine mul_le_mul' ?_ (measure_mono ?_)
  rw [mul_div_cancel₀ _ hθ.ne']
  have a : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  · simpa using ENNReal.ofReal_le_ofReal a
  exact fun δ a v => a ⟨_,v⟩

#print axioms SourcedLimits.misses
#print axioms SourcedLimits.misses_bound
#print axioms SourcedLimits.many_bounded
end SourcedLimits
