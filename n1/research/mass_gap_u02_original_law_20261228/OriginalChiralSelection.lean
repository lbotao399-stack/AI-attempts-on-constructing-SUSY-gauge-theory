import XuGap.SilentEquation
import XuGap.OriginalWard

/-!
# Actual chiral selection with zero pairwise contacts

The hypotheses concern the tested rows themselves. They allow
mixed chiralities and overlapping smearing regions if the contact
pairings vanish. No index class modulo four is postulated.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem original_dirac_row (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (u : r.slots → ℂ) :
    u ᵥ* r.actualD U = (charge *ᵥ u) ᵥ* actualU1Form r U := by
  change _ = (charge *ᵥ u) ᵥ* (charge * r.actualD U)
  rw [← vecMul_transpose,← vecMul_vecMul _ charge,vecMul_vecMul u,tuple_charge_orthogonal,
    vecMul_one]

theorem separatedSlots_charge {n : ℕ} {g f : Slot n → ℂ} (h : separatedSlots g f) :
    g ⬝ᵥ (charge *ᵥ f) = 0 := by
  simpa [equationVector] using separatedSlots_contact 1 h

def freeOfContacts {n : ℕ} (B : Matrix (Fin k) (Slot n) ℂ) : Prop :=
  ∀ i j, i ≠ j → B i ⬝ᵥ (charge *ᵥ B j) = 0

def chiralRows {n : ℕ} (B : Matrix (Fin k) (Slot n) ℂ) (z : Fin k → ℂ) : Prop :=
  ∀ i, B i ᵥ* chir = z i • B i

theorem separated_free {n : ℕ} {B : Matrix (Fin k) (Slot n) ℂ}
    (h : ∀ i j, i ≠ j → separatedSlots (B i) (B j)) : freeOfContacts B :=
  fun i j hij => separatedSlots_charge (h i j hij)

theorem axial_inSlot (h : originalActive r U) {B : Matrix (Fin k) r.slots ℂ}
    (hb : freeOfContacts B) {z : Fin k → ℂ} (hz : chiralRows B z) (j : Fin k) :
    inSlot (slotOrder r.geometry.n) (slotCount_pos _) (actualU1Form r U) B j
      ((B * originalAxial r U) j) = z j * fieldWord U masslessTuning k B := by
  have he : (B * originalAxial r U) j = z j • (B j - B j ᵥ* r.actualD U) := by
    change B j ᵥ* (chir * (1-r.actualD U)) = _
    rw [← vecMul_vecMul,hz j,vecMul_smul,vecMul_sub,vecMul_one]
  have hv := inSlot_equation_zero (slotOrder r.geometry.n) (slotCount_pos _)
    (actualU1Form r U) (actualU1Form_skew r U h) B j (charge *ᵥ B j) (fun i e => hb i j e)
  rw [he,map_smul,map_sub,inSlot_original,original_dirac_row,hv,sub_zero,smul_eq_mul]
  rfl

theorem chiral_source_selection {B : Matrix (Fin k) r.slots ℂ}
    (hb : freeOfContacts B) {z : Fin k → ℂ} (hz : chiralRows B z)
    (h : originalProduct r U B ≠ 0) : (∑ j, z j) = (originalIndex r U : ℂ) := by
  have ht := ((originalProduct_nonzero_iff r U B).mp h).1
  have he := originalAxial_ward ht B
  simp_rw [axial_inSlot ht hb hz] at he
  rw [← Finset.sum_mul] at he
  exact mul_right_cancel₀ (right_ne_zero_of_mul h) he

theorem chiral_source_indicator (r : ActualU1FiniteRegulator) (l : ℤ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (z : Fin k → ℂ)
    (hs : (∑ j, z j) = (l:ℂ))
    (hb : ∀ U, originalActive r U → freeOfContacts (B U))
    (hz : ∀ U, originalActive r U → chiralRows (B U) z) (U : r.gaugeConfig) :
    (originalIndexSector r l).indicator (fun V => originalProduct r V (B V)) U =
      originalProduct r U (B U) := by
  by_cases h : originalProduct r U (B U) = 0
  · by_cases hm : U ∈ originalIndexSector r l
    · exact Set.indicator_of_mem hm _
    exact (Set.indicator_of_not_mem hm _).trans h.symm
  have ht := ((originalProduct_nonzero_iff r U (B U)).mp h).1
  have he := (chiral_source_selection (hb U ht) (hz U ht) h).symm.trans hs
  exact Set.indicator_of_mem (show U ∈ originalIndexSector r l from ⟨ht,by exact_mod_cast he⟩) _

end XuGap

#print axioms XuGap.original_dirac_row
#print axioms XuGap.separatedSlots_charge
#print axioms XuGap.separated_free
#print axioms XuGap.axial_inSlot
#print axioms XuGap.chiral_source_selection
#print axioms XuGap.chiral_source_indicator
