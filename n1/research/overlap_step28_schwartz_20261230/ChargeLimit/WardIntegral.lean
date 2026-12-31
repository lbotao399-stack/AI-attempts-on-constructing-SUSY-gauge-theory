import ChargeLimit.WardLinear

/-! Only split a signed integral after certifying each summand.
In particular no bounded inverse of the cutoff is needed. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}

def Readable (β : ℝ) (c : SU2 → ℝ) (O : Observable N) :=
  Integrable (weighted β c O) (gaugeMeasure (N*2))

lemma readable (β : ℝ) (hc : IsCutoff c) (ho : Tame O) : Readable β c O :=
  Paper.step03.2.2.2 β c hc O ho

lemma Readable.sub (ha : Readable β c A) (hb : Readable β c B) :
    Readable β c (fun U => A U - B U) := by
  have he : weighted β c (fun U => A U - B U) = weighted β c A - weighted β c B := by
    funext U
    simp only [weighted,mul_sub,map_sub,Pi.sub_apply]
  rw [Readable,he]
  exact Integrable.sub ha hb

lemma Readable.scale (ha : Readable β c A) (z : ℂ) :
    Readable β c (fun U => z • A U) := by
  have he : weighted β c (fun U => z • A U) = fun U => z * weighted β c A U := by
    funext U
    simp only [weighted,mul_smul_comm,map_smul,smul_eq_mul]
    exact mul_left_comm _ _ _
  rw [Readable,he]
  exact Integrable.const_mul ha _

lemma expect (β : ℝ) (c : SU2 → ℝ) (O : Observable N) :
    expectation β c O = (∫ U, weighted β c O U ∂gaugeMeasure (N*2)) /
      latticeIntegral (N:=N) β c (fun _ => 1) := rfl

lemma expect_sub (ha : Readable β c A) (hb : Readable β c B) :
    expectation β c (fun U => A U - B U) = expectation β c A - expectation β c B := by
  have he (U) : weighted β c (fun U => A U - B U) U =
      weighted β c A U - weighted β c B U := by simp only [weighted,mul_sub,map_sub]
  simp_rw [expect,he]
  rw [integral_sub ha hb,sub_div]

lemma expect_scale (β : ℝ) (c : SU2 → ℝ) (z : ℂ) (O : Observable N) :
    expectation β c (fun U => z • O U) = z * expectation β c O := by
  have he (U) : weighted β c (fun U => z • O U) U = z * weighted β c O U := by
    simp only [weighted,mul_smul_comm,map_smul,smul_eq_mul]
    exact mul_left_comm _ _ _
  simp_rw [expect,he]
  rw [integral_const_mul,mul_div_assoc]

end ChargeLimit.LatticeWard
