import ActualGrowthDenseExtension432
import ActualTraceRecentering432
import ActualScalarPanel432

/-! Full actual source interface for the original U05 cell. All
physical data are on one common refinement of the given history;
the same chain, fixed free pair and mass template determine the
actual Experiment and the physical trace contact. -/
namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy GoT MeasureTheory
noncomputable section

structure ActualFixedCell (d : Cell) where
  free : ActualFreeCalibration
  freeIdentities : LiteralFreeFluxRows free
  reference_eq : d.b = free.reference
  mass : ActualMassTemplate d.C
  mass_z : d.z = massContactZ (mass.profiles .g)
  mass_g : (∫ x : GoT.E4, mass.profiles .g x) = 1

/-- The cell data are fixed before any AP experiment. The actual
physical selection is a refinement of the given history, preserving
the already measured vacuum and ratio limits. -/
def ActualAvailableOn {fam : CouplingFamily} (S : Disk fam) (E : Set ℝ)
    (n₀ M : ℝ) (k : ℕ) (d : Cell) (F : ActualFixedCell d) : Prop :=
  ∀ i, ∀ δ ∈ Ioo fam.lo fam.hi, δ ∈ E → ∀ c : ℕ → ℕ, StrictMono c →
  ∀ D r : ℝ, 0 < D → 0 < r →
    Tendsto (fun j => Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j)) atTop (𝓝 D) →
    Tendsto (fun j => rat (fam.tr δ) i (c j)) atTop (𝓝 r) →
      ∃ (a m : ℝ) (j : ℕ → ℕ) (columns : ℕ → ActualMinColumns)
        (t h : ℕ → ℝ) (Θ : Stress),
        StrictMono j ∧ 0 < a ∧
        (∃ A : ActualExperiment d (weight (deficit n₀ (S.L i) M D) M
          (volume n₀ k)) a m (fam.tr δ) i (c ∘ j) columns t h F.free.base F.mass,
          ∃ (ledger : ∀ q > d.s, ActualScalarExtraction (fam.tr δ) i q (c ∘ j)
              columns t h (A.profiles q))
            (P : ∀ q (hq : d.s < q), ActualScalarConvergence (ledger q hq)),
            ∀ q (hq : d.s < q),
              (A.panel q hq).partition = actualPartitionWord (P q hq).scalar ∧
              (A.panel q hq).wick = freeWordRead (F.free.base.read 1)) ∧
        ContactLimit a m r (S.L i ^ 4) Θ ∧
        Nonempty (ScalarTraceContrast fam δ i (c ∘ j) Θ)

theorem availableOn_of_actual {fam : CouplingFamily} {S : Disk fam} {E : Set ℝ}
    {n₀ M : ℝ} {k : ℕ} {d : Cell} {F : ActualFixedCell d}
    (h : ActualAvailableOn S E n₀ M k d F) :
    AvailableOn S E n₀ M k d := by
  intro i δ hδ hE c hc D r hD hr hDlim hrlim
  obtain ⟨a,m,j,columns,t,h,Θ,hj,ha,⟨A,ledger,P,hP⟩,H,⟨T⟩⟩ :=
    h i δ hδ hE c hc D r hD hr hDlim hrlim
  exact ⟨a,m,⟨experiment_of_actual_read A⟩,j,Θ,hj,H,⟨latticeTraceFromScalar T H ha⟩⟩

/-- Same proof of the original EnergyGrowth leaf, with the exact
actual fixed cell source and the independently supplied analytic
continuation at the exceptional couplings. -/
theorem actual_energyGrowth {fam : CouplingFamily} {S : Disk fam}
    {E : Set ℝ} {n₀ M ν : ℝ}
    (hn : 0 < n₀) (hb : PartitionBound S) (hv : CouplingRate S)
    (src : ∀ k : ℕ, ∃ (d : Cell) (F : ActualFixedCell d),
      d.k.ν ≤ ν ∧ ActualAvailableOn S E n₀ M k d F)
    (dense : GoodApproaches (fam := fam) E) (cont : LocalLimitContinuation S) :
    EnergyGrowth S := by
  apply energyGrowth_from_good_couplings hn hb hv _ dense cont
  intro k
  obtain ⟨d,F,hν,H⟩ := src k
  exact ⟨d,hν,availableOn_of_actual H⟩

end
end ChargeCalibration

#print axioms ChargeCalibration.availableOn_of_actual
#print axioms ChargeCalibration.actual_energyGrowth
