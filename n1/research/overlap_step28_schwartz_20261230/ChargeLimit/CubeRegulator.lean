import ChargeLimit.CubeActual
import ChargeLimit.CloverColumns

/-! Normalize the literal 24 clover coordinates before contracting.
The resulting scalars can differ between the two chiralities. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
open Ordered Filter
open scoped Topology SchwartzMap
variable {N : ℕ+} {L : Regulators} {Z : Normalizer} {z y : ℂ}

def current (Z : Normalizer) (z y : ℂ) : LatticeWard.Current N :=
  fun x μ α U => act (full (side α) (combo (side α) z y)) (act Z (data x U)) (μ,slot α)

theorem Equivariant.current_eq (h : Equivariant Z) (z y : ℂ)
    (x : Lattice N) (μ α : Fin 4) :
    current Z z y x μ α =
      Clover.current (z * scaleS (side α) Z) (y * scaleT (side α) Z) x μ α := by
  funext U
  rw [current,h.actual,idx_slot]

lemma Equivariant.admissible (h : Equivariant Z) (N : ℕ+) (z y : ℂ) :
    LatticeWard.Admissible (current (N:=N) Z z y) := by
  intro x μ α
  rw [h.current_eq]
  exact Clover.admissible _ _ _ _ _ _

def family (L : Regulators) (Z : ℕ → Normalizer) (z y : ℂ) :
    LatticeWard.Auxiliary L := fun n => current (Z n) z y

variable {G : ℕ → Normalizer}
open LatticeWard (insertWeights euclideanRows Compared ComparePairs)

def colS (G : ℕ → Normalizer) (α : Fin 4) := fun n => scaleS (side α) (G n)
def colT (G : ℕ → Normalizer) (α : Fin 4) := fun n => scaleT (side α) (G n)

lemma family_eq (h : ∀ n, Equivariant (G n)) (L : Regulators)
    {k : ℕ} (j : Fin (k+1)) (l : Fin k → Paper.Field) (z y : ℂ) (μ α : Fin 4) :
    insertWeights L (family L G z y) μ α j l =
      insertWeights L (Clover.family L (fun n => z*colS G α n) (fun n => y*colT G α n))
        μ α j l := by
  funext n p
  simp only [insertWeights,LatticeWard.inserted,family,(h n).current_eq,Clover.family,colS,colT]

end ChargeLimit.Cube
