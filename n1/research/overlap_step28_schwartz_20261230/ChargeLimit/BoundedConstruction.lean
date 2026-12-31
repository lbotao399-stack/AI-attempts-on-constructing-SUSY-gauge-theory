import ChargeLimit.LawConstruction
import ChargeLimit.FreeSubsequence

/-! Finite rank implies the bounded law tests. The larger class can
also use the finite-regulator comparison and subsequence extraction. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical GNS
variable {L : Regulators} {k : ℕ}

theorem AggregateLimit.bounded (h : AggregateLimit L k) : BoundedLimit L := by
  obtain ⟨A⟩ := h.spectral.split h.rank
  refine ⟨h.converges,h.regular,bounded_law_iff.mp
    ⟨_,_,_,_,A.probability,?_,A.word_mean,Eventually.of_forall fun i => moment_axioms (A.table i)⟩⟩
  intro w
  let x := fun i => ‖(A.tables i).moment w‖
  exact ⟨∑ i, x i,Finset.sum_nonneg (fun i _ => norm_nonneg _),Eventually.of_forall fun i =>
    Finset.single_le_sum (f:=x) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩

def BoundedConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (g : Test), BoundedLimit L ∧
    Tubes.Before g ∧ (∫ x, g x) ≠ 0 ∧ SeparatedSD L.table g ∧
    Passes B (measurements B L.table)

theorem BoundedConstruction.construct {B : TestFamily} (h : BoundedConstruction B) :
    Paper.SuperYangMills := by
  obtain ⟨_,_,hl,hg,hi,he,hz⟩ := h
  exact bounded_suffices B hl hg hi he hz

end ChargeLimit.Ordered

namespace ChargeLimit.Free
open Ordered Physical GNS
variable {L : Regulators} (B : TestFamily)

theorem construct_bounded (h : BoundedLimit L)
    (p : LatticeShort L) (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  obtain ⟨g,hg,hi,he⟩ := p.estimates h.converges
  exact h.euclidean B hg hi (by norm_num) he hw

def BoundedTests (D : Data) : Prop :=
  Regular D ∧ LawTests D.moment ∧ Passes B (measurements B D)

theorem bounded_subsequence (hs : L.Scaling) (hb : L.SampleBounds)
    (hp : LatticeShort L)
    (hc : ∀ φ : ℕ → ℕ, StrictMono φ → (L.along φ).Converges →
      BoundedTests B (L.along φ).table) : Paper.SuperYangMills := by
  obtain ⟨φ,hφ,h⟩ := hb.extract hs
  obtain ⟨hr,hm,hw⟩ := hc φ hφ h
  exact construct_bounded B ⟨h,hr,hm⟩ (hp.along hφ.tendsto_atTop) hw

end ChargeLimit.Free
