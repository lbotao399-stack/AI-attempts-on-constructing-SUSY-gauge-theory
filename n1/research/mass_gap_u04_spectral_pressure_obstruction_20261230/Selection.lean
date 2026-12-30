import SoftRank.Candidate

/-! A finite continuous search whose first successful input eventually receives weight one. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Matrix Finset
open XuGap.WardGram
variable {I X : Type} [Fintype I] [TopologicalSpace X]
   {M : Matrix I I ℂ} {u b : ℝ} {x y : I → ℂ}
variable {v : ℕ → I → ℂ} {i j : ℕ} {e : ℝ}

def ramp (j : ℕ) (e : ℝ) := max 0 (min 1 ((j:ℝ)*e))

theorem ramp_between (j : ℕ) (e : ℝ) : 0 ≤ ramp j e ∧ ramp j e ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_zero (h : e ≤ 0) (j : ℕ) : ramp j e = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))

theorem ramp_one (h : 0 < e) : ∀ᶠ j : ℕ in atTop, ramp j e = 1 := by
  obtain ⟨m,hm⟩ := exists_nat_ge (1/e)
  filter_upwards [eventually_ge_atTop m] with j hj
  have r := (div_le_iff₀ h).mp (hm.trans (Nat.cast_le.mpr hj))
  exact (congrArg (max 0) (min_eq_left r)).trans (max_eq_right zero_le_one)

theorem ramp_continuous (j : ℕ) : Continuous (ramp j) :=
  continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))

def search (M : Matrix I I ℂ) (u : ℝ) (v : ℕ → I → ℂ) : ℕ → (I → ℂ)
  | 0 => 0
  | j+1 => blend (ramp (j+1) (merit M u (v 0))) (v 0)
      (search M u (fun i => v (i+1)) j)

theorem search_continuous (u : ℝ) (v : ℕ → I → ℂ) (j : ℕ) :
    Continuous (fun M => search M u v j) := by
  induction j generalizing v with
  | zero => exact continuous_const
  | succ j ih =>
    have he := (ramp_continuous (j+1)).comp (merit_field (v 0) u)
    simp only [search,blend]
    exact ((Complex.continuous_ofReal.comp he).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub he)).smul (ih _))

theorem search_bound (hu : 0 ≤ u) (M : Matrix I I ℂ) (v : ℕ → I → ℂ) (j : ℕ) :
    permitted M u (search M u v j) := by
  induction j generalizing v with
  | zero =>
    simp only [search,permitted,Matrix.zero_vecMul,(len_zero _).mpr rfl]
    exact ⟨zero_le_one,hu⟩
  | succ j ih =>
    rw [search]
    by_cases h : 0 < merit M u (v 0)
    · exact permit_blend (ramp_between _ _).1 (ramp_between _ _).2 (candidate h).2 (ih _)
    rw [ramp_zero (le_of_not_gt h)]
    simpa [blend] using ih (fun i => v (i+1))

#print axioms SoftRank.ramp
#print axioms SoftRank.ramp_between
#print axioms SoftRank.ramp_zero
#print axioms SoftRank.ramp_one
#print axioms SoftRank.ramp_continuous
#print axioms SoftRank.search
#print axioms SoftRank.search_continuous
#print axioms SoftRank.search_bound

end SoftRank
end
