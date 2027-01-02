import YM.CF.Drapes.Camp
set_option autoImplicit false
noncomputable section
namespace YM.CF.Branch
open Finset Function Fock
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {I Y D G : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [TopologicalSpace D] {b : Stage Y I D G} {s t : Tag b}
  {A : Raw D I} {a r : ℝ}
def weightedEntry (b : Stage Y I D G) (a : ℝ) (i j : I) (z : ℂ) : ℝ :=
  Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖z‖
/-- Exact native support ledger dominates the exponential spatial
Schur weight. No arbitrary matrix-dimension factor. -/
lemma RootedK.weighted_rows_cols (p : RootedK s t a r A) (ha : 0≤a) (x : D) :
    (∀ i,∑ j,weightedEntry b a i j (A x i j)≤r) ∧
    (∀ j,∑ i,weightedEntry b a i j (A x i j)≤r) := by
  obtain ⟨F,C,hT,hL,hA⟩:=p
  have hh (i j : I) : weightedEntry b a i j (A x i j)≤saleM a C i j := by
    unfold weightedEntry
    rw [hA,Matrix.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro S _
    have hp := (hT S).expo i j
    by_cases hz : C S i j=0
    · have he := hp.bounded x
      rw [hz] at he
      have h0 : F S x i j=0 := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
      simp [h0,hz]
    · obtain ⟨hG,hi,hj⟩:=hp.triggered hz
      have hd : (b.F.span (b.home i) (b.home j):ℝ)≤S.card := by
        exact_mod_cast (hG.lim (b.home i) hi (b.home j) hj).le
      have hW : Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))≤rent a S :=
        Real.exp_monotone (mul_le_mul_of_nonneg_left hd ha)
      exact mul_le_mul hW (hp.bounded x) (norm_nonneg _) (rent_pos _ _).le
  exact ⟨fun i=>(sum_le_sum fun j _=>hh i j).trans (hL.rows i),
    fun j=>(sum_le_sum fun i _=>hh i j).trans (hL.cols j)⟩
end YM.CF.Branch
