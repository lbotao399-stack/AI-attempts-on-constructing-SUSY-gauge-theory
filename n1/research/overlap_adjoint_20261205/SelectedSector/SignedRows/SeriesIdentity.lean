import SignedRows.WeightedSeries

/-! Use opposite recurrences on the signed value and on the positive price of exactly the same expansion. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {α q d : ℝ}
  {l : I → ℝ} {r : J → ℝ} {E : Paths Ω α J J}
  (h : weighted E.price r r q) (lt : q < 1)

theorem power_price (E : Paths Ω α J J) (k : ℕ) :
    (E.power k).price = E.price ^ k := by
  induction k with
  | zero => rw [Paths.power,Paths.unit_price,pow_zero]
  | succ k ih => rw [Paths.power,Paths.mul_price,ih,pow_succ']

theorem sum_price (i j : J) :
    HasSum (fun k : ℕ => (E.price ^ k) i j) ((seriesPaths h lt).price i j) := by
  rw [series_price]
  simpa only [power_price] using (power_summable h lt i j).hasSum

theorem sum_read (ha : 0 ≤ α) (x : Ω) (i j : J) :
    HasSum (fun k : ℕ => (E.read x ^ k) i j) ((seriesPaths h lt).read x i j) := by
  have sm : Summable (fun k => (E.power k).read x i j) :=
    Summable.of_norm_bounded (power_summable h lt i j)
      (fun k => (E.power k).dominated ha x i j)
  have e : (seriesPaths h lt).read x i j = ∑' k, (E.power k).read x i j :=
    Entry.collect_read _ (power_summable h lt i j) ha x
  rw [e]
  simpa only [Paths.power_read _ ha] using sm.hasSum

theorem start_sum {R : Type} [AddCommGroup R] [TopologicalSpace R]
    [IsTopologicalAddGroup R] [T2Space R] {f : ℕ → R} {a b : R}
    (u : HasSum f a) (v : HasSum (fun k => f (k+1)) b) : a = f 0 + b := by
  have c := (hasSum_nat_add_iff (f := f) 1).mp v
  rw [Finset.sum_range_one,add_comm] at c
  exact u.unique c

theorem series_rec :
    (seriesPaths h lt).price = 1 + (seriesPaths h lt).price * E.price := by
  ext i j
  have s : HasSum (fun k : ℕ => (E.price ^ (k+1)) i j)
      (((seriesPaths h lt).price * E.price) i j) := by
    simp only [pow_succ, Matrix.mul_apply]
    exact hasSum_sum (f := fun u k => (E.price ^ k) i u * E.price u j)
      (fun u _ => (sum_price h lt i u).mul_right _)
  rw [Matrix.add_apply]
  simpa only [pow_zero] using start_sum (sum_price h lt i j) s

theorem series_right (ha : 0 ≤ α) (x : Ω) :
    (1-E.read x) * (seriesPaths h lt).read x = 1 := by
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  ext i j
  have s : HasSum (fun k : ℕ => (E.read x ^ (k+1)) i j)
      ((E.read x * (seriesPaths h lt).read x) i j) := by
    simp only [pow_succ', Matrix.mul_apply]
    exact hasSum_sum (f := fun u k => E.read x i u * (E.read x ^ k) u j)
      (fun u _ => (sum_read h lt ha x u j).mul_left _)
  rw [Matrix.add_apply]
  simpa only [pow_zero] using start_sum (sum_read h lt ha x i j) s

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.power_price
#print axioms XuGap.SignedRows.sum_price
#print axioms XuGap.SignedRows.sum_read
#print axioms XuGap.SignedRows.start_sum
#print axioms XuGap.SignedRows.series_rec
#print axioms XuGap.SignedRows.series_right
