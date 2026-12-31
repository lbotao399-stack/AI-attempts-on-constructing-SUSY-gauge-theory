import ChargeLimit.HaarLiteral
import ChargeLimit.ContactProduct

/-! Equality of the retained plaquettes controls every local letter,
in either orientation, hence both prescriptions for every list. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

open Finite
variable {U V : GaugeField (N*2)}

lemma plaquette_reverse (U : GaugeField N) (x : Lattice N) (i k : Fin 4) :
    plaquette U x k i = (plaquette U x i k)⁻¹ := by simp [plaquette]

lemma squares_control (h : squares U = squares V) (x : Lattice N) (i k : Fin 4) :
    plaquette U (fineSite x) i k = plaquette V (fineSite x) i k := by
  rcases lt_trichotomy i k with he|he|he
  · exact congrFun h (x,⟨(i,k),he⟩)
  · subst k
    simp [plaquette]
  rw [plaquette_reverse U _ k i,plaquette_reverse V _ k i]
  exact congrArg Inv.inv (congrFun h (x,⟨(k,i),he⟩))

lemma field_eq (h : squares U = squares V) (x : Lattice N) (l : Paper.Field) :
    latticeField x U l = latticeField x V l := by
  cases l with
  | bilinear => rfl
  | strength => simp only [latticeField,fieldStrength,squares_control h]

lemma mixed_eq (h : squares U = squares V) (Z : MatrixZ) (x : Lattice N) (l : Paper.Field) :
    Finite.mixed Z x U l = Finite.mixed Z x V l := by
  simp only [Finite.mixed,field_eq h]

lemma raw_eq (h : squares U = squares V) (Z : MatrixZ) (x : Lattice N) (l : Paper.Field) :
    raw Z x U l = raw Z x V l := by
  have hh (m : Paper.Field) : bare x U m = bare x V m := by
    cases m with
    | bilinear => rfl
    | strength i j a => exact field_eq h x (.strength i j a)
  simp only [raw,hh]

lemma literal_eq (h : squares U = squares V) (Z : MatrixZ) (w : Sites N) :
    literal Z U w = literal Z V w := by simp only [literal,mixed_eq h]

lemma complete_eq (h : squares U = squares V) (Z : MatrixZ) (w : Sites N) :
    Contact.complete Z U w = Contact.complete Z V w := by
  simp only [Contact.complete,rawWord,raw_eq h]

end ChargeLimit.Haar
