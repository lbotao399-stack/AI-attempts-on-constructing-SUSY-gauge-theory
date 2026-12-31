import ChargeLimit.MixingLocal
import ChargeLimit.MixingOrders

/-! The same two-probe and determinant criteria work on the original external rows, without a clover comparison premise. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

def original (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) (z y : ℂ) : Table B :=
  fun p => breakingSequence L hc (fun _ => euclideanRows z y) p.1.val
    (LatticeWard.first p.label) p.pair

theorem original_limit (hl : L.Scaling) (ht : ConvergesAt L D 2) (p : Slot B) (z y : ℂ) :
    Tendsto (original B L hl.cutoff z y p) atTop (𝓝 (p.read D z y)) :=
  breaking_limit (k:=1) (A:=fun _ => euclideanRows z y) (B:=euclideanRows z y)
    (g:=p.pair) hl ht (fun _ _ _ => tendsto_const_nhds) p.1.val
    (LatticeWard.first p.label) p.ordered

theorem original_columns (B : TestFamily) (hl : L.Scaling) (ht : ConvergesAt L D 2) :
    Columns D (original B L hl.cutoff 1 0) (original B L hl.cutoff 0 1) :=
  ⟨fun p => original_limit hl ht p _ _,fun p => original_limit hl ht p _ _⟩

def Pairs (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) :=
  PairTest (original B L hc 1 0) (original B L hc 0 1)

def Determinants (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) :=
  Minors (original B L hc 1 0) (original B L hc 0 1)

theorem pair_criterion (hb : BoundedLimit L) :
    Pairs B L hb.converges.cutoff ↔
      ∃ z y : ℂ, (z ≠ 0 ∨ y ≠ 0) ∧ Quiet B L z y := by
  have h := original_columns B hb.converges.scaling (at_order hb.converges 2)
  exact h.local_iff.trans (h.exists hb)

theorem determinants_iff (hl : L.Scaling) (ht : ConvergesAt L D 2) :
    Determinants B L hl.cutoff ↔ RankAtMostOne B D :=
  (original_columns B hl ht).minors

theorem agrees {G : ℕ → Cube.Normalizer} (h : Cube.Calibration L G)
    (hl : L.Scaling) (ht : ConvergesAt L D 2) :
    Pairs B L hl.cutoff ↔ Checks B L hl.cutoff G := by
  have hc := original_columns B hl ht
  exact hc.local_iff.trans (hc.minors.trans (measured_columns B h hl ht).minors.symm)

end ChargeLimit.Mixing
