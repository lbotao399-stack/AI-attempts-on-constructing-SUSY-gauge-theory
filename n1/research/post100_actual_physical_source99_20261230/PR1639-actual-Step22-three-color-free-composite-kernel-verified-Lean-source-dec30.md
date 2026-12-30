Strict PASS exact native free Wick contraction, OpenAI /root/paper_cold2. Source t06-uv20/donor/Step22FreeColorKernel.lean SHA a0f970a64553e4ce917b58369d2c1edbc370644ebbfe9e12fbc38c20259e17d7; olean 79766fd2d3b71d4d7a57838870a54f16a692032fcae849097683e4e18a6c2de7; log 3cb956188733a55e830d4c9a4d1b9920edb5dee29e450488cc57486ae26a009b. Exact Lean4.32.0 commit8c9756b28, pinned original project Mathlib package paths, minimal direct imports, one thread, --trust=0 -DwarningAsError=true -DmaxHeartbeats=1000000, cap180s. EXIT0. Log reports:
'Paper.free_composite_colour_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.freeCompositeFour_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.actual_free_Flambda_nonWick' depends on axioms: [propext, Classical.choice, Quot.sound]

Actual finite bosonic×fermionic Wick sum: exact full 81 color assignments per pair-of-pairings, counts nine vs three by trusted kernel decide on natural-valued finite indicator sum (not native_decide), exact finite sum interchange, exact rational mismatch65/576 times cB²cF² nonzero. No assumption that a composite is non-Gaussian, no proof of actual continuum short-distance from this alone. Exact author Target27e9295f blob967fa99 confirmed unchanged; pending separate direct spin/C wrapper. Failed combined file Step22FreeCompositeKernel.lean is NOT a receipt and should not be archived.

Source:

```lean
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact finite free Wick contraction of the literal physical
F12·lambda combination. This proves a non-Wick free leading tensor,
NOT a lattice short-distance or sectorwise convergence theorem. -/
namespace Paper
open Complex
open scoped BigOperators
noncomputable section
set_option simprocs false

private abbrev FourColours := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- Pairing index 0 = 01|23, 1 = 02|13, 2 = 03|12. The colour
indicator is the exact product of the two adjoint-colour Kronecker
symbols. -/
private def pairingOK (p : Fin 3) (a : FourColours) : Prop :=
  if p = 0 then a.1 = a.2.1 ∧ a.2.2.1 = a.2.2.2
  else if p = 1 then a.1 = a.2.2.1 ∧ a.2.1 = a.2.2.2
  else a.1 = a.2.2.2 ∧ a.2.1 = a.2.2.1

private instance (p : Fin 3) (a : FourColours) : Decidable (pairingOK p a) := by
  unfold pairingOK
  split_ifs <;> infer_instance

private def pairingColour (p : Fin 3) (a : FourColours) : ℂ :=
  if pairingOK p a then 1 else 0

private def pairingSign (p : Fin 3) : ℂ := if p = 1 then -1 else 1

private def colourWeight (p q : Fin 3) : ℂ :=
  ∑ a : FourColours, pairingColour p a * pairingColour q a

private def colourWeightNat (p q : Fin 3) : ℕ :=
  ∑ a : FourColours, if pairingOK p a ∧ pairingOK q a then 1 else 0

private theorem colourWeight_cast (p q : Fin 3) :
    colourWeight p q = (colourWeightNat p q : ℂ) := by
  unfold colourWeight colourWeightNat
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold pairingColour
  by_cases hp : pairingOK p a <;> by_cases hq : pairingOK q a <;>
    simp [hp,hq]

/-- Exact three-colour matching: coincident pairings have two
independent colour classes, different pairings one. Kernel arithmetic
checks the complete finite colour sum. -/
theorem free_composite_colour_weight (p q : Fin 3) :
    colourWeight p q = if p = q then 9 else 3 := by
  have h : colourWeightNat p q = if p = q then 9 else 3 := by
    fin_cases p <;> fin_cases q <;> decide
  rw [colourWeight_cast,h]
  split_ifs <;> norm_num

/-- The actual free boson and free fermion Wick tensors are multiplied
at the same four colour-summed composite insertions. Each b/f is the
pair PRODUCT before summing the adjoint colours. -/
def freeCompositeFour (b f : Fin 3 → ℂ) : ℂ :=
  ∑ a : FourColours,
    (∑ p : Fin 3, pairingColour p a * b p) *
      (∑ q : Fin 3, pairingColour q a * pairingSign q * f q)

theorem freeCompositeFour_expand (b f : Fin 3 → ℂ) :
    freeCompositeFour b f =
      ∑ p : Fin 3, ∑ q : Fin 3,
        colourWeight p q * (b p * pairingSign q * f q) := by
  calc
    freeCompositeFour b f =
      ∑ a : FourColours, ∑ p : Fin 3, ∑ q : Fin 3,
        (pairingColour p a * b p) * (pairingColour q a * pairingSign q * f q) := by
          unfold freeCompositeFour
          simp_rw [Finset.sum_mul,Finset.mul_sum]
    _ = ∑ p : Fin 3, ∑ a : FourColours, ∑ q : Fin 3,
        (pairingColour p a * b p) * (pairingColour q a * pairingSign q * f q) := Finset.sum_comm
    _ = ∑ p : Fin 3, ∑ q : Fin 3, ∑ a : FourColours,
        (pairingColour p a * b p) * (pairingColour q a * pairingSign q * f q) := by
          apply Finset.sum_congr rfl
          intro p _
          exact Finset.sum_comm
    _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro q _
          unfold colourWeight
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring

/-- Actual pair contractions each carry a factor three. The composite
Wick prediction is the sum of the signed corresponding pair products. -/
def freeCompositeWick (b f : Fin 3 → ℂ) : ℂ :=
  ∑ p : Fin 3, 9 * (b p * pairingSign p * f p)

/-- Free curvature and free spin pairing products at the four distinct
equal temporal gaps, with common normalizations. -/
def fourMagneticProducts (c : ℂ) : Fin 3 → ℂ :=
  fun p => if p = 0 then c^2 else if p = 1 then c^2/256 else c^2/81

def fourSpinProducts (c : ℂ) : Fin 3 → ℂ :=
  fun p => if p = 0 then c^2 else if p = 1 then c^2/64 else c^2/27

/-- Strict kernel proof of the explicit colour-cycle free Fλ witness,
not an assumed assertion that composite fields are non-Gaussian. -/
theorem actual_free_Flambda_nonWick (cB cF : ℂ) (hB : cB ≠ 0) (hF : cF ≠ 0) :
    freeCompositeFour (fourMagneticProducts cB) (fourSpinProducts cF) -
      freeCompositeWick (fourMagneticProducts cB) (fourSpinProducts cF) =
      (65/576:ℂ) * cB^2 * cF^2 ∧
    freeCompositeFour (fourMagneticProducts cB) (fourSpinProducts cF) ≠
      freeCompositeWick (fourMagneticProducts cB) (fourSpinProducts cF) := by
  have e : freeCompositeFour (fourMagneticProducts cB) (fourSpinProducts cF) -
      freeCompositeWick (fourMagneticProducts cB) (fourSpinProducts cF) =
      (65/576:ℂ) * cB^2 * cF^2 := by
    rw [freeCompositeFour_expand]
    simp only [free_composite_colour_weight,freeCompositeWick,Fin.sum_univ_three,
      pairingSign,fourMagneticProducts,fourSpinProducts]
    have h01 : (0:Fin 3) ≠ 1 := by decide
    have h02 : (0:Fin 3) ≠ 2 := by decide
    have h10 : (1:Fin 3) ≠ 0 := by decide
    have h12 : (1:Fin 3) ≠ 2 := by decide
    have h20 : (2:Fin 3) ≠ 0 := by decide
    have h21 : (2:Fin 3) ≠ 1 := by decide
    simp only [h01,h02,h10,h12,h20,h21,if_false,if_true] 
    ring
  refine ⟨e,?_⟩
  intro h
  rw [h,sub_self] at e
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)) (pow_ne_zero 2 hF)) e.symm

end
end Paper
#print axioms Paper.free_composite_colour_weight
#print axioms Paper.freeCompositeFour_expand
#print axioms Paper.actual_free_Flambda_nonWick

```
