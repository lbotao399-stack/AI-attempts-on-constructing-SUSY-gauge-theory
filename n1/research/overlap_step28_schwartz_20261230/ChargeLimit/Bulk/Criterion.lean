import ChargeLimit.Bulk.Limits
import ChargeLimit.OneFieldBatch

/-! The complete batch criterion with only the action-restricted lattice integrals, including both implications for the unchanged paper target. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

open Physical GNS Spectrum

def RestrictedConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (H : Estimates L.c) (S : Type)
    (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    RestrictedLimits L H (adaptive L) P (fun s => Tubes.euclidean (M s)) ∧
      OneField.Batches B P M

theorem criterion (B : TestFamily) : Paper.SuperYangMills ↔ RestrictedConstruction B := by
  rw [OneField.batch_criterion B]
  constructor
  · rintro ⟨L,S,I,P,M,h,hb⟩
    obtain ⟨H⟩ := pressure h.cutoff
    have g : L.Scaling := ⟨h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity⟩
    exact ⟨L,H,S,I,P,M,localize h H (fallback g),hb⟩
  rintro ⟨L,H,S,I,P,M,h,hb⟩
  exact ⟨L,S,I,P,M,recover h,hb⟩

end ChargeLimit.Bulk
