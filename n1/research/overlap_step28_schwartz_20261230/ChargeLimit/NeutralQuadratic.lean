import ChargeLimit.NeutralLower
import ChargeLimit.ScalarTail

/-! Compare the two quadratic coefficients. Only nonnegativity of
the additive polynomial and an elementary cubic tail bound are needed. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

open MeasureTheory Filter
open Minor (fermionic)
open ScalarMass (term_nonneg term_integrable)

open ScalarMass (mass source low)
open Pressure (rate)
variable {z x y s : ℝ}

lemma drop_tail (h : ∀ z ∈ Set.Ioc (0:ℝ) 1, x ≤ y + z*s) : x ≤ y := by
  by_contra! he
  obtain ⟨z,hz,ht⟩ := exists_between (lt_min zero_lt_one
    (div_pos (sub_pos.mpr he) (by positivity : 0 < |s|+1)))
  obtain ⟨hl,hr⟩ := lt_min_iff.mp ht
  have hs := (lt_div_iff₀ (by positivity)).mp hr
  linarith [h z ⟨hz,hl.le⟩,mul_le_mul_of_nonneg_left (le_abs_self s) hz.le]

theorem quadratic (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hN : 3 ≤ N.val)
    (U : GaugeField (N*2)) :
    (second (pairsCount N) + rate N) * term β κ 0 U ≤ term β κ 2 U := by
  by_cases hu : wilsonWeight β κ U = 0
  · simp [ScalarMass.term,hu]
  let p := source (opposite N) (fermionLinks U)
  have hv := (wilsonFamily N β hc).regular U hu
  have hp : ScalarMass.Positive p := (ScalarMass.balanced (opposite N) hv).pos
  apply drop_tail (s:=wilsonWeight β κ U * p.eval 1)
  intro z hz
  have hh := lower β hc hN hu hz.1
  have he := hh.trans (mul_le_mul_of_nonneg_left (hp.tail hz.1.le hz.2 3)
    ((wilsonFamily N β hc).nonneg U))
  have h₁ := first β hc hw U
  apply le_of_mul_le_mul_left _ (pow_pos hz.1 2)
  simp only [p,ScalarMass.term,low,Finset.sum_range_succ,Finset.sum_range_zero,
    pow_zero,mul_one,zero_add,pow_one] at h₁ he ⊢
  linarith only [he,congrArg (· * z) h₁]

end ChargeLimit.Neutral
