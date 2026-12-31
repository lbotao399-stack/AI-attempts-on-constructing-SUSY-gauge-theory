import ChargeLimit.MixingMeasured

/-! The calibrated clover insertion is linear in the two multipliers even at a fixed regulator. A multiplier may depend on the output component. -/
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

abbrev Factors := Fin 4 → ℕ → ℂ

def family (L : Regulators) (G : ℕ → Cube.Normalizer) (u v : Factors) :
    Auxiliary L := fun n x μ α => Cube.current (G n) (u α n) (v α n) x μ α

lemma admissible (h : Cube.Calibration L G) (u v : Factors) (n : ℕ) :
    LatticeWard.Admissible (family L G u v n) :=
  fun x μ α => (h.equivariant n).admissible _ _ _ x μ α

lemma pair_split (hz : Cube.Equivariant Z) {O : Observable N} (ho : Tame O)
    (β : ℝ) (hc : IsCutoff c) (u v : ℂ) (x : Lattice N) (μ α : Fin 4) :
    LatticeWard.pair β c O (Cube.current Z u v x μ α) =
      u * LatticeWard.pair β c O (Cube.current Z 1 0 x μ α) +
      v * LatticeWard.pair β c O (Cube.current Z 0 1 x μ α) := by
  rw [hz.current_eq,hz.current_eq,hz.current_eq,one_mul,zero_mul,zero_mul,one_mul]
  exact Clover.split_pair ho β hc _ _ _ _ _ _ _

lemma insert_split (h : Cube.Calibration L G) (hc : IsCutoff L.c) (u v : Factors)
    (μ α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (n : ℕ)
    (x : Fin (k+1) → Lattice (L.N n)) :
    insertWeights L (family L G u v) μ α j l n x =
      u α n * insertWeights L (Cube.family L G 1 0) μ α j l n x +
      v α n * insertWeights L (Cube.family L G 0 1) μ α j l n x :=
  pair_split (h.equivariant n) (smooth_letters _ _ _).tame _ hc _ _ _ _ _

end ChargeLimit.Mixing
