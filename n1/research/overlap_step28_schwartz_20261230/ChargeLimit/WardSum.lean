import ChargeLimit.WardIntegral

/-! Finite sums inside the literal signed expectation. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {ι : Type} [Fintype ι] {F : ι → Observable N}

lemma density_sum (β : ℝ) (c : SU2 → ℝ) (F : ι → Observable N) (U) :
    weighted β c (fun V => ∑ i, F i V) U = ∑ i, weighted β c (F i) U := by
  simp only [weighted,Finset.mul_sum,map_sum]

lemma readable_sum (h : ∀ i, Readable β c (F i)) :
    Readable β c (fun U => ∑ i, F i U) := by
  rw [Readable,show weighted β c (fun V => ∑ i, F i V) =
    (fun U => ∑ i, weighted β c (F i) U) from funext (density_sum β c F)]
  exact integrable_finsetSum _ fun i _ => h i

lemma expect_sum (h : ∀ i, Readable β c (F i)) :
    expectation β c (fun U => ∑ i, F i U) = ∑ i, expectation β c (F i) := by
  simp_rw [expect,density_sum]
  rw [integral_finsetSum _ (fun i _ => h i),Finset.sum_div]

theorem expect_combo (h : ∀ i, Readable β c (F i)) (z : ι → ℂ) :
    expectation β c (fun U => ∑ i, z i • F i U) = ∑ i, z i * expectation β c (F i) := by
  rw [expect_sum (F:=fun i U => z i • F i U) (fun i => (h i).scale (z i))]
  exact Finset.sum_congr rfl fun _ _ => expect_scale _ _ _ _

lemma expect_zero (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :
    expectation (N:=N) β c (fun _ => 0) = 0 := by
  simp [expect,weighted]

end ChargeLimit.LatticeWard
