import XuGap.Sprint27JointTable
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The complete ordered U01 source with measured rows first

Use the original left source coefficient even when the vacuum vanishes.
Slot order, contact, gauge configuration and the row arguments are shared.
No identification with a magnetic periodic-spin ket is assumed.
-/
noncomputable section
namespace XuGap.Sprint27
open ExteriorAlgebra
open XuGap.ActualFiniteSU2OverlapU01

variable {n k : ℕ} [NeZero n] {W : Type} [AddCommGroup W] [Module ℂ W]

abbrev Fine (n : ℕ) := Fin (slotCount n) → ℂ
abbrev Tags (k : ℕ) := Fin k → ℂ

/-- Write the quadratic ½ ηᵀ C⁻¹ η as a sum over all ordered pairs.
Each exponential is exactly 1 plus that square-zero monomial. -/
def microContact (n : ℕ) : List (PairData (Fine n)) :=
  (List.ofFn fun i : Fin (slotCount n) => List.ofFn fun j : Fin (slotCount n) =>
    (orderedMatrix ((charge : Op n)⁻¹) i j / 2, basisLetter i, basisLetter j)).flatten

def slotRow (i : Fin (slotCount n)) : Slot n → ℂ := fun j => basisLetter i (slotOrder n j)

def rawRows (U : Config n) (m : ℝ) (l : List (Slot n → ℂ)) : ℂ :=
  leftSourceCoefficient U m l.length l.get

theorem rawRows_ofFn (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ) :
    rawRows U m (List.ofFn f) = leftSourceCoefficient U m k f := by
  have aux (l : List (Slot n → ℂ)) (h : l.length = k)
      (e : ∀ i : Fin l.length, l.get i = f (Fin.cast h i)) :
      rawRows U m l = leftSourceCoefficient U m k f := by
    subst k
    rw [rawRows, show l.get = f from funext e]
  apply aux _ (List.length_ofFn)
  intro i
  simp
  exact congrArg f (Fin.ext rfl)

def remaining (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (J : List (Fin k)) : Grass (Fine n) :=
  assemble (fun K => rawRows U m (J.map f ++ K.map slotRow))

def ordinary (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ) : Grass (Tags k × Fine n) :=
  table (remaining U m f)

abbrev labels (s : Finset (Fin k)) := (s.sort (· ≤ ·)).map coord

/-- All bidegrees of the finite Berezin polynomial, in the original left
order. The sign uses the *total* length of the concatenated list. -/
theorem actual_mixed (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (s : Finset (Fin k)) (r : Finset (Fin (slotCount n))) :
    coeff (labels r) (extract (labels s) (ordinary U m f)) =
      rawRows U m ((s.sort (· ≤ ·)).map f ++ (r.sort (· ≤ ·)).map slotRow) := by
  rw [ordinary, labels, labels, extract_table, remaining, coeff_assemble]

theorem actual_reset (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (s : Finset (Fin k)) (B : Fine n →ₗ[ℂ] W) :
    extract (labels s) (reset (microContact n) B (ordinary U m f)) =
      map B (contact (inverseList (microContact n)) * remaining U m f (s.sort (· ≤ ·))) := by
  rw [ordinary, labels, table_reset]

theorem actual_return (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (B : Fine n →ₗ[ℂ] W) :
    coeff [] (extract (labels Finset.univ) (reset (microContact n) B (ordinary U m f))) =
      leftSourceCoefficient U m k f := by
  rw [ordinary, labels, table_return, remaining, empty_assemble, Fin.sort_univ,
    List.map_nil, List.append_nil, ← List.ofFn_eq_map, rawRows_ofFn]

/-- The only conversion needed for the full left coefficient. -/
def phase (k : ℕ) : ℂ := (-1 : ℂ) ^ (k * (k-1) / 2)

theorem field_return (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (B : Fine n →ₗ[ℂ] W) :
    phase k * coeff [] (extract (labels Finset.univ)
      (reset (microContact n) B (ordinary U m f))) = fieldWord U m k f := by
  rw [actual_return, leftSourceCoefficient, phase, ← mul_assoc, ← mul_pow]
  simp

/-- Add measured noise only in the measured variables. -/
def noisy (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (N : List (PairData (Tags k))) : Grass (Tags k × Fine n) :=
  map (LinearMap.inl ℂ (Tags k) (Fine n)) (contact N) * ordinary U m f

theorem projected_ordinary (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (s : Finset (Fin k)) :
    coeff (labels s) (map (fstTag (Tags k) (Fine n)) (ordinary U m f)) =
      rawRows U m ((s.sort (· ≤ ·)).map f) := by
  rw [← empty_return _ (microContact n) (LinearMap.id : Fine n →ₗ[ℂ] Fine n),
    ordinary, labels, table_return, remaining, empty_assemble, List.map_nil, List.append_nil]

theorem projected_noisy (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (N : List (PairData (Tags k))) (B : Fine n →ₗ[ℂ] W) (s : Finset (Fin k)) :
    coeff [] (extract (labels s) (reset (microContact n) B (noisy U m f N))) =
      coeff (labels s) (contact N * map (fstTag (Tags k) (Fine n)) (ordinary U m f)) := by
  have h : (fstTag (Tags k) (Fine n)).comp (LinearMap.inl ℂ (Tags k) (Fine n)) =
      LinearMap.id := rfl
  rw [empty_return, noisy, map_mul, ← AlgHom.comp_apply, map_comp_map, h, map_id, AlgHom.id_apply]

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.rawRows_ofFn
#print axioms XuGap.Sprint27.actual_mixed
#print axioms XuGap.Sprint27.actual_reset
#print axioms XuGap.Sprint27.actual_return
#print axioms XuGap.Sprint27.field_return
#print axioms XuGap.Sprint27.projected_ordinary
#print axioms XuGap.Sprint27.projected_noisy
