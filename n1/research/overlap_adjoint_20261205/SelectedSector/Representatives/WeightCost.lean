import LatticeDag.OneMap

/-! The cutoff price of a prescribed common real factor. The bound
is uniform in the period, including the finitely many coarse cutoffs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

def Subpower (tr : Trajectory) (Z : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i N, |Z i N| ≤ C * tr.a N ^ (-ε)

theorem coeff_above {n : ℕ} {P : Raw} (hP : P ∈ polyDim n) {l : List Factor}
    (hl : n < LatticeGap.wordWeight l) : coeff l P = 0 := by
  change coeffL l P = 0
  have hp : P ∈ rawDim n := hP.1
  clear hP
  induction hp using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ hi hj => rw [map_add,hi,hj,add_zero]
  | smul _ _ _ hi => rw [map_smul,hi,smul_zero]
  | mem _ h =>
    obtain ⟨u,_,hu,rfl⟩ := h
    exact (coeff_word l u).trans (if_neg fun e => (not_le_of_gt hl) (by rw [← e]; exact hu))

variable {tr : Trajectory} {Z : ℕ → ℕ → ℝ}

theorem Subpower.price (hZ : Subpower tr Z) (ε : ℝ) (hε : 0 < ε) (d : ℝ) (hd : 0 ≤ d) :
    ∃ C : ℝ, ∀ i N, |Z i N| ≤ C * tr.a N ^ (-ε - d) := by
  obtain ⟨C,hC⟩ := hZ ε hε
  obtain ⟨B,hB⟩ := tr.a_lim.bddAbove_range
  refine ⟨|C| * B ^ d,fun i N => ?_⟩
  have ha := tr.a_pos N
  have hN : tr.a N ≤ B := hB (Set.mem_range_self N)
  calc
    _ ≤ C * tr.a N ^ (-ε) := hC i N
    _ ≤ |C| * tr.a N ^ (-ε) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ha.le _)
    _ = |C| * tr.a N ^ d * tr.a N ^ (-ε - d) := by
      rw [mul_assoc, ← Real.rpow_add ha, show d + (-ε - d) = -ε by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hN hd) (abs_nonneg C))
        (Real.rpow_nonneg ha.le _)

theorem Subpower.word (hZ : Subpower tr Z) {n : ℕ} {P : Raw} (hP : P ∈ polyDim n)
    (l : List Factor) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ i N, ‖coeff l ((Z i N : ℂ) • P)‖ ≤
      C * tr.a N ^ (-ε - ((n : ℝ) - LatticeGap.wordWeight l) / 2) := by
  rcases le_or_gt (LatticeGap.wordWeight l) n with hl|hl
  · have hd : 0 ≤ ((n:ℝ) - LatticeGap.wordWeight l) / 2 :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) (by norm_num)
    obtain ⟨C,hC⟩ := hZ.price ε hε _ hd
    refine ⟨‖coeff l P‖ * C,fun i N => ?_⟩
    rw [coeff_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm |Z i N|,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i N) (norm_nonneg _)
  · exact ⟨0,fun i N => by rw [coeff_smul,coeff_above hP hl,mul_zero,norm_zero,zero_mul]⟩

theorem Subpower.good (hZ : Subpower tr Z) {n : ℕ} {P : Raw} (hP : P ∈ polyDim n) :
    Good tr n (fun i N => Finsupp.single [] ((Z i N : ℂ) • P)) := by
  constructor
  · intro i N γ
    by_cases h : γ = []
    · subst γ
      rw [Finsupp.single_eq_same]
      exact Submodule.smul_mem _ _ hP
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact zero_mem _
  · intro γ l ε hε
    by_cases h : γ = []
    · subst γ
      simpa only [Finsupp.single_eq_same,List.length_nil,Nat.cast_zero,
        mul_zero,sub_zero] using hZ.word hP l ε hε
    · refine ⟨0, fun i N => ?_⟩
      rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      change ‖coeffL l 0‖ ≤ _
      simp

#print axioms XuGap.SelectedSector.Subpower
#print axioms XuGap.SelectedSector.coeff_above
#print axioms XuGap.SelectedSector.Subpower.price
#print axioms XuGap.SelectedSector.Subpower.word
#print axioms XuGap.SelectedSector.Subpower.good
end XuGap.SelectedSector
