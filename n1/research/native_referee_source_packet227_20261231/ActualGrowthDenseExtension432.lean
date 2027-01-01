import ChargeCalibration.Growth
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Sequences

/-! Dense-good-coupling extension of the exact DAG growth leaf.
Original finite-volume Ward sources exclude a countable set of
couplings. The continuation of the SAME history's positive vacuum
and ratio limits supplies a continuous local energy graph. The
closed inequality then fills every exceptional coupling without
refitting any current or requiring Ward tests there. -/
namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

def GrowthOn {fam : CouplingFamily} (S : Disk fam) (E : Set ℝ) : Prop :=
  ∀ η > 0, ∃ C : ℝ, ∀ i δ, δ ∈ Ioo fam.lo fam.hi → δ ∈ E →
    ∀ c, StrictMono c → ∀ H r e, LimitsAt S δ i c H r e →
      |e| ≤ C * Real.exp (η * H)

/-- A local branch of actual limits on one further common history.
The branch is defined on an entire neighborhood, not merely at
the original good couplings. All three original values are retained. -/
structure LocalLimitContinuation {fam : CouplingFamily} (S : Disk fam) : Prop where
  extend : ∀ i δ, δ ∈ Ioo fam.lo fam.hi → ∀ c, StrictMono c →
    ∀ H r e, LimitsAt S δ i c H r e →
      ∃ (j : ℕ → ℕ) (H' r' e' : ℝ → ℝ),
        StrictMono j ∧ H' δ = H ∧ r' δ = r ∧ e' δ = e ∧
        ContinuousAt H' δ ∧ ContinuousAt e' δ ∧
        ∀ᶠ x in 𝓝 δ, LimitsAt S x i (c ∘ j) (H' x) (r' x) (e' x)

/-- For every interior point, a sequence of good couplings in that
interval converges to it. A countable discarded set has this property.
Keeping this scalar fact separate avoids any measure-theoretic
assumption on the current normalization. -/
def GoodApproaches {fam : CouplingFamily} (E : Set ℝ) : Prop :=
  ∀ δ ∈ Ioo fam.lo fam.hi, ∃ x : ℕ → ℝ,
    Tendsto x atTop (𝓝 δ) ∧ ∀ n, x n ∈ Ioo fam.lo fam.hi ∧ x n ∈ E

theorem growth_of_dense_good {fam : CouplingFamily} {S : Disk fam} {E : Set ℝ}
    (src : GrowthOn S E) (dense : GoodApproaches (fam := fam) E)
    (cont : LocalLimitContinuation S) : EnergyGrowth S := by
  intro η hη
  obtain ⟨C, hC⟩ := src η hη
  refine ⟨C, ?_⟩
  intro i δ hδ c hc H r e hs
  obtain ⟨j, H', r', e', hj, hH, hr, he, hHC, heC, hlim⟩ :=
    cont.extend i δ hδ c hc H r e hs
  obtain ⟨x, hx, hxmem⟩ := dense δ hδ
  have hrow := hx.eventually hlim
  have hineq : ∀ᶠ n in atTop,
      |e' (x n)| ≤ C * Real.exp (η * H' (x n)) := by
    filter_upwards [hrow] with n hn
    exact hC i (x n) (hxmem n).1 (hxmem n).2 (c ∘ j)
      (hc.comp hj) _ _ _ hn
  have heL : Tendsto (fun n => |e' (x n)|) atTop (𝓝 |e|) := by
    have ht := (heC.tendsto.comp hx).abs
    simpa only [Function.comp_apply, he] using ht
  have hHL : Tendsto (fun n => C * Real.exp (η * H' (x n))) atTop
      (𝓝 (C * Real.exp (η * H))) := by
    have h0 : Tendsto (fun n => H' (x n)) atTop (𝓝 H) := by
      simpa only [Function.comp_apply, hH] using hHC.tendsto.comp hx
    exact ((Real.continuous_exp.continuousAt.tendsto.comp (h0.const_mul η)).const_mul C)
  exact le_of_tendsto_of_tendsto heL hHL hineq

end ChargeCalibration

#print axioms ChargeCalibration.growth_of_dense_good

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

/-- Actual physical calibration may discard a common dense-complement
set of exceptional couplings before constructing the currents. -/
def AvailableOn {fam : CouplingFamily} (S : Disk fam) (E : Set ℝ)
    (n₀ M : ℝ) (k : ℕ) (d : Cell) : Prop :=
  ∀ i, ∀ δ ∈ Ioo fam.lo fam.hi, δ ∈ E → ∀ c : ℕ → ℕ, StrictMono c →
  ∀ D r : ℝ, 0 < D → 0 < r →
    Tendsto (fun j => Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j)) atTop (𝓝 D) →
    Tendsto (fun j => rat (fam.tr δ) i (c j)) atTop (𝓝 r) →
      ∃ a m : ℝ, Nonempty (Experiment d (weight
        (deficit n₀ (S.L i) M D) M (volume n₀ k)) a m) ∧
        Realized S δ i c r a m

def SmallCellsOn {fam : CouplingFamily} (S : Disk fam) (E : Set ℝ)
    (n₀ M ν : ℝ) : Prop :=
  ∀ k : ℕ, ∃ d : Cell, d.k.ν ≤ ν ∧ AvailableOn S E n₀ M k d

theorem growthOn_of_upper {fam : CouplingFamily} {S : Disk fam}
    {E : Set ℝ} {n₀ M B ν : ℝ}
    (hn : 0 < n₀) (hu : Upper S B) (hv : CouplingRate S)
    (src : SmallCellsOn S E n₀ M ν) : GrowthOn S E := by
  intro η hη
  obtain ⟨k, hk⟩ := XuGap.originalU05ShrinkCell851 n₀ ν (η*n₀^4) (by positivity)
  obtain ⟨d, hν, hs⟩ := src k
  obtain ⟨q₀, hq₀⟩ := cutoff_exists d
  have hcell : (d.k.ν+1)*volume n₀ k ≤ η*n₀^4 :=
    (mul_le_mul_of_nonneg_right (add_le_add_right hν 1) (volume_nonneg _ _)).trans hk
  let M' := max 0 (max M (B / n₀^4))
  have hm : M ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B / n₀^4 ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  have hM' : 0 ≤ M' := le_max_left _ _
  refine ⟨constant d q₀ n₀ M' η, ?_⟩
  intro i δ hδ hE c hc H r e h
  have hh := shifted_nonneg hn hb (deficit_floor hu (Ioo_subset_Icc_self hδ) h)
  obtain ⟨a,m,⟨X⟩,hx⟩ := hs i δ hδ hE c hc _ r (Real.exp_pos _) h.pos h.vacuum h.ratio
  obtain ⟨X'⟩ := shift_experiment (S := S) (i := i) hn hm X
  obtain ⟨ha, he⟩ := cell_bound hq₀ hh hM' (volume_nonneg n₀ k) hcell X'
  rw [energy_eq hv hδ h ha hx, constant, mul_assoc, ← recover_exponent M' H η hn]
  exact he

/-- Same final DAG leaf with weaker actual interacting source;
the dense extension is analytic and does not manufacture fields. -/
theorem energyGrowth_from_good_couplings {fam : CouplingFamily} {S : Disk fam}
    {E : Set ℝ} {n₀ M ν : ℝ}
    (hn : 0 < n₀) (hb : PartitionBound S) (hv : CouplingRate S)
    (src : SmallCellsOn S E n₀ M ν)
    (dense : GoodApproaches (fam := fam) E)
    (cont : LocalLimitContinuation S) : EnergyGrowth S := by
  obtain ⟨_, hu⟩ := upper_exists hb
  exact growth_of_dense_good (growthOn_of_upper hn hu hv src) dense cont

end ChargeCalibration

#print axioms ChargeCalibration.growthOn_of_upper
#print axioms ChargeCalibration.energyGrowth_from_good_couplings

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

/-- Original trajectory excludes a countable union of isolated
microscopic zero sets; its complement supplies the exact good
approach sequences used by the final closed inequality. -/
theorem goodApproaches_countable_exception {fam : CouplingFamily}
    {bad : Set ℝ} (hb : bad.Countable) : GoodApproaches (fam := fam) badᶜ := by
  intro δ hδ
  have hc : δ ∈ closure (Ioo fam.lo fam.hi ∩ badᶜ) :=
    ((hb.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo) hδ
  obtain ⟨x,hx,hl⟩ := mem_closure_iff_seq_limit.mp hc
  exact ⟨x,hl,hx⟩

end ChargeCalibration

#print axioms ChargeCalibration.goodApproaches_countable_exception
