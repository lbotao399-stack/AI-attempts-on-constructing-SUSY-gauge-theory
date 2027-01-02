import TargetThinPolynomials.Parity
import TargetThinPolynomials.FullSum

/-! Represent the two genuine seam contributions with a single finite index. Coefficients include the fourth power of the lattice spacing. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
abbrev Sample (X : RawArray p K Z) (m n : ℕ) :=
  (X.R × Test) × (Lattice (K m n) × Bool)

def arm (X : RawArray p K Z) (v : X.R) (b : Bool) : X.R :=
  if b then v else X.turn (-1,-1) • v

theorem arm_cost (b : Bool) {v : X.R} {d : ℕ} {a : ℝ} {x : Lattice (K m n)}
    (h : costs d a (X.Φ m n v x)) : costs d a (X.Φ m n (arm X v b) x) := by
  cases b with
  | true => exact h
  | false =>
    have he : X.Φ m n (arm X v false) x = fun U => gluinoParity (X.Φ m n v x U) := by
      funext U
      exact X.parity m n v x U
    rw [he]
    exact h.parity

theorem arm_reach (b : Bool) {v : X.R} {d : ℕ} (h : reaches X d v) :
    reaches X d (arm X v b) := by
  cases b with
  | true => exact h
  | false =>
    intro m n x i hi U
    change absent i (X.Φ m n (X.turn (-1,-1) • v) x U)
    rw [X.parity]
    exact (h m n x i hi U).parity

def weight (X : RawArray p K Z) (m n : ℕ) (e : X.R × Test)
    (j : Lattice (K m n) × Bool) : ℂ :=
  ((p m / K m n : ℝ) : ℂ)^4 * wrapped (p m) j.2 e.2 (position (p m / K m n) j.1)

def atom (X : RawArray p K Z) (m n : ℕ) (i : Sample X m n) : Observable (K m n) :=
  X.Φ m n (arm X i.1.1 i.2.2) i.2.1

def pieceAt (X : RawArray p K Z) (m n t : ℕ) (i : Sample X m n) : Observable (K m n) :=
  fun U => residue t i.2.1 U (atom X m n i U)

theorem atom_tame (i : Sample X m n) : Tame (atom X m n i) := X.tame _ _ _ _

theorem piece_tame (t : ℕ) (i : Sample X m n) : Tame (pieceAt X m n t i) :=
  tame_residue (atom_tame i) t i.2.1

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.Sample
#print axioms TargetThinPolynomials.arm
#print axioms TargetThinPolynomials.arm_cost
#print axioms TargetThinPolynomials.arm_reach
#print axioms TargetThinPolynomials.weight
#print axioms TargetThinPolynomials.atom
#print axioms TargetThinPolynomials.pieceAt
#print axioms TargetThinPolynomials.atom_tame
#print axioms TargetThinPolynomials.piece_tame
