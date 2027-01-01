import NativeBound.Prices

/-! Pay finitely many initial ratios once. Later inverse constants can vary with the level. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}

def ratioAt (tr : Trajectory) (s : ℕ) := tr.a s / tr.a (s+1)

theorem ratio_pos (tr : Trajectory) (s : ℕ) : 0 < ratioAt tr s :=
  div_pos (tr.a_pos _) (tr.a_pos _)

def Slow (tr : Trajectory) (c : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, c s ≤ ratioAt tr s ^ ε

theorem bounded_slow (h : Tendsto (ratioAt tr) atTop atTop) {c : ℕ → ℝ} {C : ℝ}
    (u : ∀ᶠ s in atTop, c s ≤ C) : Slow tr c := by
  intro ε e
  filter_upwards [u,((tendsto_rpow_atTop e).comp h).eventually (eventually_ge_atTop C)]
    with s a b
  exact a.trans b

theorem early {c : ℕ → ℝ} (a : Slow tr c) {ε : ℝ} (e : 0 < ε) :
    ∃ B : ℕ → ℝ, (∀ s, 1 ≤ B s) ∧ ∀ s, c s * B (s+1) ≤ B s * ratioAt tr s ^ ε := by
  obtain ⟨k,h⟩ := eventually_atTop.mp (a ε e)
  let f := fun s => max 1 (c s / ratioAt tr s ^ ε)
  let B := fun s => ∏ i ∈ Finset.Ico s k, f i
  have b : ∀ J : Finset ℕ, 1 ≤ ∏ i ∈ J, f i := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i s p ih =>
      rw [Finset.prod_insert p]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih
  refine ⟨B,fun s => b _,fun s => ?_⟩
  by_cases l : s < k
  · have m : c s ≤ f s * ratioAt tr s ^ ε :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (ratio_pos tr s) _)).mp (le_max_right _ _)
    have u : B s = f s * B (s+1) := by
      unfold B
      rw [← Finset.insert_Ico_add_one_left_eq_Ico l,Finset.prod_insert]
      simp
    rw [u,mul_right_comm (f s)]
    exact mul_le_mul_of_nonneg_right m (zero_le_one.trans (b _))
  · have j := le_of_not_gt l
    unfold B
    rw [Finset.Ico_eq_empty_of_le j,Finset.Ico_eq_empty_of_le (j.trans (Nat.le_succ _)),
      Finset.prod_empty,mul_one,one_mul]
    exact h s j

end NativeBound

#print axioms NativeBound.ratio_pos
#print axioms NativeBound.bounded_slow
#print axioms NativeBound.early
