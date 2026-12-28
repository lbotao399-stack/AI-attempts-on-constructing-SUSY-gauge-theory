import XuGap.EquationVector

/-!
# Exact physical normalization and spatial support of a contact

The local condition concerns the actual rows. An earlier equation row
containing the Dirac kernel is not automatically local.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01

variable {n k : ℕ}

def separatedSlots (g f : Slot n → ℂ) : Prop :=
  ∀ i j, g i ≠ 0 → f j ≠ 0 → i.1 ≠ j.1 ∨ i.2.2 ≠ j.2.2

theorem separatedSlots_local {x y : Site n} (h : x ≠ y)
    {g f : Slot n → ℂ} (hg : ∀ i, i.1 ≠ x → g i = 0) (hf : ∀ j, j.1 ≠ y → f j = 0) :
    separatedSlots g f := by
  intro i j hi hj
  left
  have hx : i.1 = x := Classical.byContradiction fun he => hi (hg i he)
  have hy : j.1 = y := Classical.byContradiction fun he => hj (hf j he)
  rwa [hx,hy]

theorem separatedSlots_contact (a : ℝ) {g f : Slot n → ℂ} (h : separatedSlots g f) :
    g ⬝ᵥ equationVector a f = 0 := by
  rw [equationVector,dotProduct_smul,smul_eq_mul]
  suffices hh : g ⬝ᵥ (charge *ᵥ f) = 0 by rw [hh,mul_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : g i = 0
  · rw [hi,zero_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : f j = 0
  · rw [hj,mul_zero]
  have hz : ¬(i.1 = j.1 ∧ i.2.2 = j.2.2) := by
    rintro ⟨hx,hc⟩
    exact (h i j hi hj).elim (· hx) (· hc)
  simp only [charge,ActualFiniteSU2OverlapU01.liftSpin,if_neg hz,zero_mul]

theorem equation_contact_units {a : ℝ} (ha : 0 ≤ a) (g f : Slot n → ℂ) :
    smearedGluinoRow a g ⬝ᵥ equationVector a f =
      (a^4 : ℝ) * (g ⬝ᵥ (charge *ᵥ f)) := by
  change ((((a^2 * Real.sqrt a : ℝ) : ℂ) • g) ⬝ᵥ equationVector a f) = _
  rw [smul_dotProduct,equationVector,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← Complex.ofReal_mul]
  have he : a^2 * Real.sqrt a * (a * Real.sqrt a) = a^4 := by
    calc
      _ = a^3 * (Real.sqrt a)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ha]; ring
  rw [he]

variable [NeZero n]

theorem equation_separated (U : Config n) {β : ℝ}
    (h : ActualFiniteSU2OverlapU01.gaugeDensity β U ≠ 0) (a m : ℝ)
    (B : Matrix (Fin k) (Slot n) ℂ) (u f : Slot n → ℂ)
    (hu : separatedSlots u f) (hb : ∀ j, separatedSlots (B j) f) :
    fieldWord U m (k+2) (appendedRows B u (equationRow a m U f)) = 0 := by
  have hz (j : Fin k) : (B *ᵥ equationVector a f) j = 0 :=
    separatedSlots_contact a (hb j)
  simp only [equation_contact U h,separatedSlots_contact a hu,hz,mul_zero,zero_mul,
    Finset.sum_const_zero,sub_zero]

theorem equation_current_separated (U : Config n) {x y : Site n} (h : x ≠ y)
    (μ α : Fin 4) (f : Slot n → ℂ) (hf : ∀ j, j.1 ≠ y → f j = 0) :
    separatedSlots (supercurrentRow U x μ α) f ∧ separatedSlots (curvatureTraceRow U x α) f :=
  ⟨separatedSlots_local h (supercurrent_offsite U x μ α) hf,
   separatedSlots_local h (trace_offsite U x α) hf⟩

end XuGap

#print axioms XuGap.separatedSlots_local
#print axioms XuGap.separatedSlots_contact
#print axioms XuGap.equation_contact_units
#print axioms XuGap.equation_separated
#print axioms XuGap.equation_current_separated
