import ExactContacts.Order
import ExactContacts.Diagonal
import SectorGap.BlockSite
import LatticeCharacter.Raw

/-!
# Inverse on the same ordered coefficients

The chiral quarter turn multiplies a nonzero contact by minus one.
Thus the inverse of the correction in SectorGap is its chiral conjugate.
This identity holds in the free algebra, even off the grouped subspace.
Only its identification with the finite ordered field needs support.
-/

noncomputable section
open LatticeGap LatticeCharacter XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualMicroscopicRowsU01 SectorGap.LocalOrder
namespace ExactContacts

theorem pairing_supported : Supported fermion Wick.pairing := by
  constructor
  · rintro ⟨(_|_),_⟩ ⟨(_|_),_⟩ h <;> first | contradiction | simp [Wick.pairing,Wick.metric]
  · rintro ⟨(_|_),_⟩ h
    · funext q; simp [Wick.pairing,Wick.metric]
    · contradiction

theorem pass_eq (p : Factor) : pass fermion p = Wick.parity p.1 := by
  rcases p with ⟨(_|_),_⟩ <;> rfl

theorem erase_eq (p : Factor) (Q : Raw) :
    Wick.erase p Q = cut fermion (Wick.pairing p) Q := by
  induction Q using by_letters with
  | one => rw [Wick.erase,Wick.remove_one,cut_one]
  | cons y Q ih => rw [Wick.erase_cons,cut_cons,ih,pass_eq]
  | add P Q hp hq => rw [map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smul,map_smul,hp]

theorem cut_neg {X : Type} (o : X → Bool) (r : X → ℂ) (P : FreeAlgebra ℂ X) :
    cut o (-r) P = -cut o r P := by
  simpa only [neg_one_smul] using cut_smul o (-1) r P

theorem correct_eq (P : Raw) : Wick.correct P = wick fermion (-Wick.pairing) P := by
  induction P using by_letters with
  | one => rw [wick_one]; exact Wick.correct_word []
  | cons p P ih =>
    rw [Wick.correct_cons,Wick.create,ih,erase_eq,wick_cons,Pi.neg_apply,cut_neg,sub_neg_eq_add]
  | add P Q hp hq => rw [map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smul,map_smul,hp]

theorem spin_phase (α β : Fin 4) (h : chargeSpin α β ≠ 0) :
    spinPhase α * spinPhase β = -1 := by
  rw [chargeSpin_literal] at h
  fin_cases α <;> fin_cases β <;> simp [spinPhase,Complex.I_sq] at h ⊢

theorem pairing_phase : pull factorPhase Wick.pairing = -Wick.pairing := by
  apply pull_neg
  rintro ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩ ⟨(⟨es,ρ,σ⟩|⟨es,β⟩),j⟩ h <;>
    try simp [Wick.pairing,Wick.metric] at h
  exact spin_phase α β (fun e => by simp [e] at h)

theorem chiral_wick (P : Raw) :
    wick fermion Wick.pairing (rawQuarter P) = rawQuarter (Wick.correct P) := by
  rw [correct_eq,← pairing_phase]
  exact diagonal_wick fermion factorPhase Wick.pairing P

theorem chiral_inverse (P : Raw) :
    wick fermion Wick.pairing P = rawQuarter (Wick.correct
      (rawQuarter (rawQuarter (rawQuarter P)))) := by
  rw [← chiral_wick,rawQuarter_four]

theorem wick_correct (P : Raw) :
    wick fermion Wick.pairing (Wick.correct P) = P := by
  rw [correct_eq,wick_inv' pairing_supported]

theorem correct_wick (P : Raw) :
    Wick.correct (wick fermion Wick.pairing P) = P := by
  rw [correct_eq,wick_inv pairing_supported]

end ExactContacts
