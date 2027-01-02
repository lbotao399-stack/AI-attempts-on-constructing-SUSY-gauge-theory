import ExactContacts.Substitution
import ExactContacts.Returns

/-!
# Pull the slot pairing back along the actual lattice stencil

The link field is fixed but arbitrary. The output is a raw word with
link-dependent coefficients. No division by a fermion determinant or
by a vacuum expectation occurs.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix

namespace ExactContacts
variable {n : ℕ} [NeZero n]

def fermion : Factor → Bool
  | (.gluino _ _, _) => true
  | (.curv _ _ _, _) => false

/-- Slotwise pullback in lattice units, with the original order on both legs. -/
def pairAt (U : Config n) (x : Site n) : Factor → Factor → ℂ
  | (.gluino ds α, i), (.gluino es β, j) => kernel U ds es (x, α, i) (x, β, j)
  | _, _ => 0

theorem site_supported (U : Config n) (x : Site n) : Supported fermion (pairAt U x) := by
  constructor
  · rintro ⟨(_|_),_⟩ ⟨(_|_),_⟩ h <;> first | rfl | contradiction
  · rintro ⟨(_|_),_⟩ h
    · funext q; rcases q with ⟨(_|_),_⟩ <;> rfl
    · contradiction

def rowAt (U : Config n) (x : Site n) : Factor → Slot n → ℂ
  | (.gluino ds α, i) => contract (charge (n := n)) (spinDiffs U ds (x, α, i)) id
  | (.curv _ _ _, _) => 0

theorem row_pair (U : Config n) (x : Site n) (p : Factor)
    (es : List (Fin 4)) (β : Fin 4) (j : Fin 3) :
    pairAt U x p (.gluino es β, j) =
      ∑ k, spinDiffs U es (x, β, j) k * rowAt U x p k := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩
  · simp [pairAt, rowAt]
  simp only [pairAt, kernel, rowAt, Matrix.mul_apply, Matrix.transpose_apply, contract_apply,
    id_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem site_substitution (U : Config n) (x : Site n) :
    Substitution fermion (fun _ => true) (pairAt U x) (charge (n := n))
      (FreeAlgebra.lift ℂ (factorAt U x)) (rowAt U x) := by
  constructor
  · rintro ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩ P
    · simp only [FreeAlgebra.lift_ι_apply, factorAt, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, rowAt, cut_zero, sub_zero]
    rw [FreeAlgebra.lift_ι_apply]
    exact wick_form _ _ (spinDiffs U ds (x,α,i)) id _
  · rintro p ⟨(⟨ds,μ,ν⟩|⟨es,β⟩),j⟩ P
    · rcases p with ⟨(_|_),_⟩ <;> simp [FreeAlgebra.lift_ι_apply, factorAt,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, pass, fermion, pairAt]
    rw [FreeAlgebra.lift_ι_apply, row_pair]
    exact cut_form _ _ (spinDiffs U es (x,β,j)) id _ (fun _ => rfl) _

/-- Ordered evaluation of an arbitrary polynomial. -/
theorem wick_site (U : Config n) (x : Site n) (P : Raw) :
    wick (fun _ => true) (charge (n := n)) (FreeAlgebra.lift ℂ (factorAt U x) P) =
      FreeAlgebra.lift ℂ (factorAt U x) (wick fermion (pairAt U x) P) :=
  (site_substitution U x).wick_map P

/-- After a field-independent correction the only pair kernel remaining
is the exact difference. All products of differences, including
multiple disjoint contractions in the same field, are retained. -/
theorem residual_site (U : Config n) (x : Site n) {B : Factor → Factor → ℂ}
    (h : Supported fermion B) (P : Raw) :
    wick (fun _ => true) (charge (n := n))
        (FreeAlgebra.lift ℂ (factorAt U x) (wick fermion (-B) P)) =
      FreeAlgebra.lift ℂ (factorAt U x) (wick fermion (pairAt U x - B) P) := by
  rw [wick_site, wick_add (site_supported U x) h.neg, sub_eq_add_neg]

/-- Agreement on the contributing positions is enough, including repetitions. -/
theorem cancel_at (U : Config n) (x : Site n) {B : Factor → Factor → ℂ}
    (h : Supported fermion B) {l : List Factor}
    (e : l.Pairwise fun p q => pairAt U x p q = B p q) :
    wick (fun _ => true) (charge (n := n))
        (FreeAlgebra.lift ℂ (factorAt U x) (wick fermion (-B) (word l))) =
      FreeAlgebra.lift ℂ (factorAt U x) (word l) := by
  have g : Supported fermion (0 : Factor → Factor → ℂ) :=
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  have d : Supported fermion (pairAt U x - B) := (site_supported U x).add h.neg
  rw [residual_site U x h]
  change FreeAlgebra.lift ℂ (factorAt U x) (wick fermion _ (letters l)) = _
  rw [wick_agree d g (e.imp fun {_ _} a => sub_eq_zero.mpr a), wick_zero]
  rfl

end ExactContacts
