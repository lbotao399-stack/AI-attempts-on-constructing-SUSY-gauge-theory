import SelectedSector.History

/-! A comparison on just the fixed compensated aggregate. The older
individual inner and outer limits imply this one comparison along
any cofinal assignment of separated radii. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1600000

open NativeGWActualPair9OrderedFixedSource947 NativeGWActualPair9OrderedSharedHistory947
open NativePairActualVacuumSource947
variable {X J₀ P₁ P₂ Period Cutoff : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Fintype J₀] [Fintype P₁] [DecidableEq P₁] [Fintype P₂] [DecidableEq P₂]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {patch : Set X} {n : ℕ} [NeZero n] {S₀ : ActualPair9FixedRoster μ patch n J₀}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable (H₀ : History S₀ P₁ P₂ Period Cutoff)

def History.matches (P : Periodic A ξ ξP) : Prop :=
  ∃ d : Period → ℕ, Tendsto d H₀.p atTop ∧ ∀ ε : ℝ, 0 < ε →
    ∃ᶠ D in H₀.p, ∃ᶠ t in H₀.c D, ‖(H₀.reading D t : ℂ) -
      P.observed P.m 1 (d D) * (H₀.mass:ℂ)‖ < ε

theorem History.lower (hm : H₀.matches P) :
    ξP = ξ ∧ 0 < H₀.mass ∧
    S₀.lowerMargin / (vacuumCeiling H₀.Cv S₀.x n * H₀.mass) ≤ ξ.re ∧
    0 < ξ.re ∧ ξ.im = 0 := by
  obtain ⟨d,hd,h⟩ := hm
  refine ⟨P.same,P.aggregate_limit hd H₀.reading H₀.mass S₀.lowerMargin _
    H₀.nonneg S₀.lowerMargin_pos (Real.exp_pos _) ?_ h⟩
  exact H₀.finite.mono (fun _ e => e.mono fun _ hx => hx.2)

omit [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] in
theorem History.of_sum (d : Period → ℕ) (hd : Tendsto d H₀.p atTop)
    (v : Period → ℝ)
    (inner : ∀ᶠ D in H₀.p, Tendsto (H₀.reading D) (H₀.c D) (𝓝 (v D)))
    (outer : Tendsto (fun D => (v D:ℂ)) H₀.p (𝓝 (ξP * (H₀.mass:ℂ)))) :
    H₀.matches P := by
  letI := H₀.period
  refine ⟨d,hd,fun ε he => ?_⟩
  rw [P.same] at outer
  have h := outer.sub ((P.aggregate.comp hd).mul_const (H₀.mass:ℂ))
  rw [sub_self] at h
  have h0 := Metric.tendsto_nhds.mp h _ (half_pos he)
  apply Eventually.frequently
  filter_upwards [inner,h0] with D hD hm
  letI := H₀.cutoff D
  apply Eventually.frequently
  have ht := (Complex.continuous_ofReal.tendsto _).comp hD
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos he)] with t h'
  rw [dist_zero_right,←dist_eq_norm] at hm
  rw [←dist_eq_norm]
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add h' hm).trans_eq (add_halves ε))

omit [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] in
theorem History.of_ordered (d : Period → ℕ) (hd : Tendsto d H₀.p atTop)
    (v : J₀ → Period → ℝ)
    (inner : ∀ᶠ D in H₀.p, ∀ i,
      Tendsto (fun t => H₀.N i D t / H₀.Z D t) (H₀.c D) (𝓝 (v i D)))
    (outer : ∀ i, Tendsto (fun D => (v i D:ℂ)) H₀.p
      (𝓝 (ξP * ((H₀.d^8*H₀.fMass i*H₀.gMass i:ℝ):ℂ)))) :
    H₀.matches P := by
  apply H₀.of_sum d hd (fun D => ∑ i, v i D)
  · filter_upwards [inner] with D hD
    exact tendsto_finset_sum Finset.univ (fun i _ => hD i)
  simpa only [History.mass,Complex.ofReal_sum,Finset.mul_sum] using
    (tendsto_finset_sum Finset.univ (fun i _ => outer i))

#print axioms XuGap.SelectedSector.History.matches
#print axioms XuGap.SelectedSector.History.lower
#print axioms XuGap.SelectedSector.History.of_sum
#print axioms XuGap.SelectedSector.History.of_ordered
end XuGap.SelectedSector
