import ChargeLimit.CenterLink

/-! An arbitrary ordered literal external word in centered coordinates.
For distinct sites the six-unit subtractions cancel exactly. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Finite (letters MatrixZ sites rawWord)
variable {k : ℕ} {y : Fin k → Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field}

def ext (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N) : Mark N :=
  fun U => convertRaw N (letters Z l y U)

lemma ext_tame (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N) :
    Tame (ext Z l y) :=
  (LatticeWard.smooth_letters Z l y).tame.map (convertRaw N)

theorem ext_raw (Z : MatrixZ) (l : Fin k → Paper.Field) (hy : Function.Injective y)
    (U : GaugeField (N*2)) :
    ext Z l y U = rawWord Z U (sites l y) := by
  have h := Contact.average_disjoint Z U (sites l y) (Finite.sites_nodup hy l)
  rw [Finite.sites_literal,← Contact.wick_one] at h
  rw [ext,← h,invert]

lemma ext_remote (Z : MatrixZ) (l : Fin k → Paper.Field)
    (h : ∀ j, x ≠ y j) (U : GaugeField (N*2)) : remote x (letters Z l y U) :=
  fun s a => (word Z l y U).quiet (i:=(x,s,a)) h

end ChargeLimit.Center
