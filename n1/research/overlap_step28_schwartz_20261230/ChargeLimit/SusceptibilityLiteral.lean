import ChargeLimit.SusceptibilityOdd

/-! The literal susceptibility uses both subtracted chiral fields at
every coarse site, with diagonal terms included and no mesh factors. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

def field (U : GaugeField (N*2)) :=
  (1/2:ℂ) • ∑ x : Lattice N,
    (latticeField x U (.bilinear true) + latticeField x U (.bilinear false))

def susceptibility (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) :=
  expectation (N:=N) β κ (fun U => field U ^ 2)

theorem literal (U : GaugeField (N*2)) :
    field U = scalar N - (pairsCount N:ℂ) • 1 := by
  rw [ScalarMass.literal U,Finset.sum_add_distrib,smul_add,Finset.sum_const,
    Finset.card_univ]
  have e : (1/2:ℂ) • (Fintype.card (Lattice N) • (12 • (1 : Grassmann N))) =
      (pairsCount N:ℂ) • 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,smul_smul]
    congr 1
    simp only [pairsCount,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    ring
  rw [e,add_sub_cancel_right]
  rfl

lemma square (N : ℕ+) :
    (scalar N - (pairsCount N:ℂ) • 1)^2 =
      scalar N ^ 2 - (2*(pairsCount N:ℂ)) • scalar N +
        ((pairsCount N:ℂ)^2) • (1 : Grassmann N) := by
  simp only [pow_two,mul_sub,_root_.sub_mul,mul_smul_comm,smul_mul_assoc,
    mul_one,one_mul]
  module

end ChargeLimit.Susceptibility
