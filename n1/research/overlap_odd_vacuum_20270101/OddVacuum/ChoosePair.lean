import OddVacuum.PairedList

/-! A deterministic single-row test. The functional can include the full ordered expectation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Exchange

variable {n : ℕ} [NeZero n]

theorem choose (F : Obs n →ₗ[ℂ] ℂ) (P : Obs n) :
    ∃ x : Slot n, ‖F (bilinear n * P)‖ ≤
      (6*(n:ℝ)^4) * ‖F (mon [x,mate x] * P)‖ := by
  classical
  obtain ⟨x,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun i : Slot n => ‖F (mon [i,mate i] * P)‖) Finset.univ_nonempty
  refine ⟨x,?_⟩
  rw [bilinear,smul_mul_assoc,map_smul,norm_smul,norm_inv,Complex.norm_ofNat,
    Finset.sum_mul,map_sum,← pair_slots]
  calc
    _ ≤ (2:ℝ)⁻¹ * ∑ i : Slot n, ‖F (rawPair i * P)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (2:ℝ)⁻¹ * ∑ _i : Slot n, ‖F (mon [x,mate x] * P)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [row_shape,smul_mul_assoc,map_smul,norm_smul,phase_norm,one_mul]
      exact h i hi
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem choose_list (F : Obs n →ₗ[ℂ] ℂ) (j : ℕ) :
    ∃ xs : List (Slot n), xs.length = j ∧
      ‖F (bilinear n ^ j)‖ ≤ (6*(n:ℝ)^4)^j * ‖F (mon (pairs xs))‖ := by
  induction j generalizing F with
  | zero => exact ⟨[],rfl, by simp [pairs,mon]⟩
  | succ j ih =>
    obtain ⟨x,h⟩ := choose F (bilinear n ^ j)
    obtain ⟨xs,hl,e⟩ := ih (F.comp (LinearMap.mulLeft ℂ (mon [x,mate x])))
    refine ⟨x::xs, by simp [hl], ?_⟩
    rw [pow_succ',pow_succ',pairs,mon_append,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left e (by positivity))

end OddVacuum

#print axioms OddVacuum.choose
#print axioms OddVacuum.choose_list
