import LatticeGap.FilledWeightSevenHalvesOddRead
import XuGap.ActualU1WilsonFrameU01

/-! Concrete weight-four pure gauge and spin-derivative bare carriers.
One derivative and one undifferentiated spin row cannot contact at the
same endpoint on the actual n≥2 periodic lattice. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightFour
open FilledCentered
variable {n : ℕ} [NeZero n]

theorem advance_ne_self (hn : 1 < n) (x : Site n) (μ : Fin 4) : advance x μ ≠ x := by
  have hv : coord (advance x μ) μ = coord x μ + 1 := by
    fin_cases μ <;> simp [advance,coord]
  intro h
  rw [h] at hv
  have e := congrArg Fin.val hv
  simp only [Fin.val_add] at e
  have hone : (1 : Fin n).val = 1 := by simp [Fin.val_one, Nat.mod_eq_of_lt hn]
  rw [hone] at e
  have hx := (coord x μ).isLt
  by_cases hlt : (coord x μ).val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at e
    omega
  · have he : (coord x μ).val + 1 = n := by omega
    rw [he,Nat.mod_self] at e
    omega

theorem diff_same_site_zero (hn : 1 < n) (U : Config n) (μ : Fin 4)
    (i j : Slot n) (h : i.1 = j.1) : wilsonDiff U μ i j = 0 := by
  have h1 : ¬ j.1 = advance i.1 μ := by rw [← h]; exact Ne.symm (advance_ne_self hn i.1 μ)
  have h2 : ¬ i.1 = advance j.1 μ := by rw [h]; exact Ne.symm (advance_ne_self hn j.1 μ)
  simp [wilsonDiff,shift,h1,h2,Matrix.star_apply]

/-- Literal spin row with no derivative and with one original centered
covariant difference, at the same base point. -/
def unitRow (x : Site n) (α : Fin 4) (c : Fin 3) : NativeRow n :=
  (1 : Op n) (x,α,c)
def derivRow (U : Config n) (x : Site n) (μ α : Fin 4) (c : Fin 3) : NativeRow n :=
  wilsonDiff U μ (x,α,c)

theorem one_derivative_contact_zero (hn : 1 < n) (U : Config n) (x : Site n)
    (μ α β : Fin 4) (c : Fin 3) : fineContact (unitRow x α c) (derivRow U x μ β c) = 0 := by
  apply XuGap.ActualFilledCenteredNative948.fineContact_zero_of_site_disjoint
  intro i j hij
  by_cases hi : i = (x,α,c)
  · right
    subst i
    exact diff_same_site_zero hn U μ (x,β,c) j hij
  · left
    simp [unitRow,Matrix.one_apply,Ne.symm hi]

/-- The actual invariant local derivative-pair Raw basis, and pure gauge
clover pair Raw basis. The first has one derivative, the latter no spin. -/
def spinPairRaw (μ α β : Fin 4) (c : Fin 3) : Raw :=
  word [(.gluino [] α,c),(.gluino [μ] β,c)]
def gaugePairRaw (ρ σ ξ ν : Fin 4) (c : Fin 3) : Raw :=
  word [(.curv [] ρ σ,c),(.curv [] ξ ν,c)]

theorem spinPair_no_contact (hn : 1 < n) (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (μ α β : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (spinPairRaw μ α β c) = polyAt a U x (spinPairRaw μ α β c) := by
  rw [spinPairRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_pair,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [show fineContact ((1 : Op n) (x,α,c)) (wilsonDiff U μ (x,β,c)) = 0 from one_derivative_contact_zero hn U x μ α β c]
  simp only [map_zero,smul_zero,add_zero]
  rw [← Real.rpow_add ha]
  norm_num

theorem gaugePair_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ ξ ν : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (gaugePairRaw ρ σ ξ ν c) = polyAt a U x (gaugePairRaw ρ σ ξ ν c) := by
  rw [gaugePairRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_empty,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← Real.rpow_add ha]
  norm_num
  rw [← map_mul, Algebra.algebraMap_eq_smul_one]
  rw [← smul_assoc, Complex.real_smul]

#print axioms advance_ne_self
#print axioms diff_same_site_zero
#print axioms one_derivative_contact_zero
#print axioms spinPair_no_contact
#print axioms gaugePair_no_contact
end LatticeGap.FilledWeightFour
end
