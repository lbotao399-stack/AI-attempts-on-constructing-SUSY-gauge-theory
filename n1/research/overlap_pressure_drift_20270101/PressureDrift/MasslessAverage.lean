import PressureDrift.Whole
import PressureWindow.MasslessAverage

/-! The two applications of PressureWindow.MasslessAverage with the fixed-area estimate and the two original trial readings. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace PressureDrift

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy LatticeDag.Compact
open LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.ChargeWitness LatticeOpen NativeStages
open SelectedVacua

universe u v

theorem interval_of_massless_averaged_stages {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (size : Energy.PartitionSize S)
    (low : VacuumShare.LateFloor S (l*K)) (sign : Energy.EnergyNonneg S)
    (area : PressureRatio.Sublevel S (l*K) C₁) {κ : ℝ}
    (reads : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      TrialShift.ReadPair.{u,v} (TrialShift.strip fam h0 hI) κ C₁ (l*K) K i N) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ StageZero P op D X n o) :
    PressureWindow.RealInterval fam C₁ Q true :=
  PressureWindow.interval_of_massless_averaged_stages lat hK S h0 hI
    (trial_full lat hK h0 hI size low sign area reads) cond rest

theorem finalAE_of_massless_averaged_stages {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (size : Energy.PartitionSize S)
    (low : VacuumShare.LateFloor S (l*K)) (sign : Energy.EnergyNonneg S)
    (area : PressureRatio.Sublevel S (l*K) C₁) {κ : ℝ}
    (reads : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      TrialShift.ReadPair.{u,v} (TrialShift.strip fam h0 hI) κ C₁ (l*K) K i N) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ StageZero P op D X n o) :
    LatticeGap.FinalAE :=
  (interval_of_massless_averaged_stages lat hK S h0 hI size low sign area reads cond rest).finalAE h0 hI

end PressureDrift

#print axioms PressureDrift.interval_of_massless_averaged_stages
#print axioms PressureDrift.finalAE_of_massless_averaged_stages
