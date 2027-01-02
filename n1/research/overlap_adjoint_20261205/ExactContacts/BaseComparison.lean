import ExactContacts.BasePeriod

/-! # Comparing all compact tests with one base-period tail -/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (i N : ℕ)

theorem local_upper {K : Set (E4 × E4)} {r : ℝ}
    (q : ∀ z ∈ K, r ≤ separation X.d z) :
    localMass X i N K ≤ 256 * awayMass X i N r := by
  rw [over_sheets,awayMass]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have b (s t : Sheet) : onSheets X i N K x y s t ≤
      if r ≤ radius x y then siteWeight X i N x y else 0 := by
    unfold onSheets
    by_cases a : locations X N (copySite x s,copySite y t) ∈ K
    · rw [Set.indicator_of_mem a,if_pos ((q _ a).trans_eq (radius_eq X N x y s t))]
    rw [Set.indicator_of_not_mem a]
    split
    · exact site_nonneg _ _ _ _ _
    exact le_rfl
  refine le_trans (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => b s t) ?_
  simp only [Finset.sum_const,Finset.card_univ,Sheet,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

def undividedTail {n : ℕ} [NeZero n] (β r : ℝ) :=
  ∑ x : Site n, ∑ y : Site n, if r ≤ radius x y then edge β x y else 0

theorem away_formula (r : ℝ) :
    awayMass X i N r =
      (X.Z i N * P.tr.a N)^2 * undividedTail (n:=X.size N) (P.tr.β i N) r /
        (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
  simp only [awayMass,undividedTail,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split <;> simp [siteWeight]

theorem away_lower_iff (r b : ℝ) :
    b ≤ awayMass X i N r ↔
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
        (X.Z i N * P.tr.a N)^2 * undividedTail (n:=X.size N) (P.tr.β i N) r := by
  rw [away_formula,le_div_iff₀ (MagneticVacuum.original_pos X i N)]

end ExactContacts.Marked
