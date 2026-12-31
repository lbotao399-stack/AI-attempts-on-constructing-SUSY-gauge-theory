import ChargeLimit.MixingSelection

/-! The physical ratio is the ordered bare ratio times the ratio of the two equivariant normalizations. One scalar per chirality fixes the first calibrated coefficient. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}
variable {G : ℕ → Cube.Normalizer} {N : ℕ+} {Z : Cube.Normalizer}
variable {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
open Finite Contact

abbrev Runs := Bool → ℕ → Transport.Run

def Valid (a : Runs) := ∀ c, Transport.Schedule atTop (a c)

def ratio (G : ℕ → Cube.Normalizer) (a : Runs) : Factors := fun α n =>
  Transport.second (a (Cube.side α) n) / Transport.first (a (Cube.side α) n) *
    (Cube.colS G α n / Cube.colT G α n)

def scale (G : ℕ → Cube.Normalizer) (a : Runs) : Factors := fun α n =>
  Cube.colS G α n / Transport.first (a (Cube.side α) n)

def fitted (L : Regulators) (G : ℕ → Cube.Normalizer) (a : Runs) : Auxiliary L :=
  fun n x μ α => Clover.current
    (scale G a α n * Transport.first (a (Cube.side α) n))
    (scale G a α n * Transport.second (a (Cube.side α) n)) x μ α

variable {a : Runs}

lemma fitted_ok (L : Regulators) (G : ℕ → Cube.Normalizer) (a : Runs) (n : ℕ) :
    LatticeWard.Admissible (fitted L G a n) :=
  fun x μ α => Clover.admissible _ _ _ x μ α

lemma fitted_eq (h : Cube.Calibration L G) (a : Runs) {n : ℕ} (α : Fin 4)
    (hn : Transport.first (a (Cube.side α) n) ≠ 0)
    (x : Lattice (L.N n)) (μ : Fin 4) :
    fitted L G a n x μ α = family L G 1 (ratio G a) n x μ α := by
  have ht := (h.nonzero n α).2
  rw [fitted,family,(h.equivariant n).current_eq,Pi.one_apply,Pi.one_apply,one_mul]
  change Clover.current _ _ x μ α =
    Clover.current (Cube.colS G α n) (ratio G a α n * Cube.colT G α n) x μ α
  rw [scale,div_mul_cancel₀ _ hn]
  have he : Cube.colS G α n / Transport.first (a (Cube.side α) n) *
      Transport.second (a (Cube.side α) n) = ratio G a α n * Cube.colT G α n := by
    rw [ratio]
    field_simp
  rw [he]

end ChargeLimit.Mixing
