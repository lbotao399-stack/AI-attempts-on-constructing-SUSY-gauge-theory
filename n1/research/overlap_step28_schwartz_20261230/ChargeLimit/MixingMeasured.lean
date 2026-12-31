import ChargeLimit.MixingCriterion
import ChargeLimit.CubeBridge

/-! Measured breaking sequences on the actual clover columns of the Pauli-adjoint lattice. The spectator remains external. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

variable {G : ℕ → Cube.Normalizer}

def probe (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c)
    (M : Auxiliary L) : Table B :=
  fun p => measuredSequence L hc M p.1.val (Fin.last 1) (LatticeWard.first p.label) p.pair

lemma measured_limit (hl : L.Scaling) (ht : ConvergesAt L D 2) {M : Auxiliary L}
    (hj : ∀ n, LatticeWard.Admissible (M n)) (hm : ComparePairs L M z y) (p : Slot B) :
    Tendsto (probe B L hl.cutoff M p) atTop (𝓝 (p.read D z y)) := by
  have hv := ((compared_iff ht).mp (hm p.1 p.label)).divergence hl hj p.ordered
  simp only [divergenceAt,signed_last,place_last] at hv
  exact hv

def column (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) (G : ℕ → Cube.Normalizer)
    (z y : ℂ) := probe B L hc (Cube.family L G z y)

theorem measured_columns (B : TestFamily) (h : Cube.Calibration L G)
    (hl : L.Scaling) (ht : ConvergesAt L D 2) :
    Columns D (column B L hl.cutoff G 1 0) (column B L hl.cutoff G 0 1) :=
  ⟨measured_limit hl ht (fun n => (h.equivariant n).admissible _ _ _) h.first,
    measured_limit hl ht (fun n => (h.equivariant n).admissible _ _ _) h.second⟩

end ChargeLimit.Mixing
