import PhysicalSector.Uniform
import LatticeDag.Split.Lattice

/-! Lower bounds and comparison for the two *normalized* finite integrals.
No interchange of a coupling-dependent cutoff with a universal cutoff. -/
noncomputable section
open Filter Set Topology LatticeGap LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {S : Disk fam} {k : ℕ}

theorem small_iff (size : PartitionSize S) :
    SmallBoxes S k ↔ ∀ i < k, ∀ x ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop,
      b ≤ Real.exp (-S.w x i N) * ZP fam x i N := by
  constructor
  · rintro ⟨A, h⟩ i hi x hx
    exact ⟨_, Real.exp_pos (-A), Eventually.of_forall fun N => h i hi N x hx⟩
  intro h
  have a (i : ℕ) (hi : i < k) : ∃ b > 0, ∀ N, ∀ x ∈ fam.I, b ≤ (S.FP i N x).re := by
    refine compact_lower (f := fun N x => (S.FP i N x).re) isCompact_Icc ?_ ?_
    · intro x hx ε hε
      exact (disk_control size i x hx ε hε).mono fun _ hy N => (hy N).2
    intro x hx
    have e (N : ℕ) : (S.FP i N x).re = Real.exp (-S.w x i N) * ZP fam x i N := by
      rw [S.FP_eq i N x hx, Complex.ofReal_re]
    simp_rw [e]
    exact all_cutoffs _ (fun N => mul_pos (Real.exp_pos _) (positive_family fam x i N).2) (h i hi x hx)
  obtain ⟨b, pos, hb⟩ := finite_lower (H := fun i b => ∀ N, ∀ x ∈ fam.I, b ≤ (S.FP i N x).re)
    (fun _ _ _ e h' N x hx => e.trans (h' N x hx)) k a
  refine ⟨-Real.log b, fun i hi N x hx => ?_⟩
  rw [neg_neg, Real.exp_log pos]
  simpa only [S.FP_eq i N x hx, Complex.ofReal_re] using hb i hi N x hx

theorem twist_dense (size : PartitionSize S) {D : Set ℝ} (sub : D ⊆ fam.I)
    (dense : fam.I ⊆ closure D)
    (h : ∀ i, ∀ x ∈ D, ∀ ε > 0, ∀ᶠ N in atTop,
      Real.exp (-S.w x i N) * ZP fam x i N ≤ Real.exp (-S.w x i N) * ZA fam x i N + ε) :
    TwistBound S := by
  intro i x hx ε he
  have e : 0 < ε/3 := by positivity
  obtain ⟨y, hy, yd⟩ := mem_closure_iff_nhds.mp (dense hx) _ (disk_control size i x hx _ e)
  filter_upwards [h i y yd _ e] with N hN
  obtain ⟨a, b⟩ := hy N
  rw [S.F_eq i N y (sub yd), S.F_eq i N x hx, Complex.ofReal_re, Complex.ofReal_re] at a
  rw [S.FP_eq i N y (sub yd), S.FP_eq i N x hx, Complex.ofReal_re, Complex.ofReal_re] at b
  linarith [(abs_lt.mp a).2, (abs_lt.mp b).1]

/-- The conditions on the first boxes are pointwise in the coupling.
Comparison may be checked on any dense subset of the interval. -/
theorem family_estimates {j l K : ℕ} {C₁ : ℝ} {W : ℕ → ℕ → ℂ → ℂ}
    (lat : Lattices fam j l) (hK : 0 < K) (form : Formulas S W) (bound : PartitionBound S)
    (point : OnePoint S) (rate : CouplingRate S) (shift : CouplingShift fam l K C₁)
    (growth : EnergyGrowth S) (sign : EnergyNonneg S)
    (small : ∀ i < l * K, ∀ x ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop,
      b ≤ Real.exp (-S.w x i N) * ZP fam x i N)
    {D : Set ℝ} (sub : D ⊆ fam.I) (dense : fam.I ⊆ closure D)
    (twist : ∀ i, ∀ x ∈ D, ∀ ε > 0, ∀ᶠ N in atTop,
      Real.exp (-S.w x i N) * ZP fam x i N ≤ Real.exp (-S.w x i N) * ZA fam x i N + ε) :
    CoreLeaves S (l*K) K C₁ := by
  have size := partitionSize form partition_holomorphic rate bound
  exact ⟨size, point, twist_dense size sub dense twist, (small_iff size).mpr small,
    rate, lat.twoBoxes hK shift, growth, sign⟩

#print axioms PhysicalSector.small_iff
#print axioms PhysicalSector.twist_dense
#print axioms PhysicalSector.family_estimates
end PhysicalSector
