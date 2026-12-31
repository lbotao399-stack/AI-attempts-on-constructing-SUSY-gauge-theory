import ChargeLimit.WardCurrent

/-! Exact normalized Ward identity for an arbitrary tame current.
Changing the current affects only the splitting of the force. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}

def pair (β : ℝ) (c : SU2 → ℝ) (O B : Observable N) :=
  expectation β c (fun U => O U * B U)

theorem current_term (ho : Smooth O) (hj : Admissible J) (β : ℝ) (hc : IsCutoff c)
    (p : Lattice N) (α : Fin 4) :
    Readable β c (fun U => O U * divergence J p α U) ∧
    pair β c O (divergence J p α) =
      ∑ μ, (pair β c O (J p μ α) - pair β c O (J (p - unitStep μ) μ α)) := by
  have hi (y : Lattice N) (μ : Fin 4) :
      Readable β c (fun U => O U * J y μ α U) := readable β hc (ho.tame.mul (hj y μ α))
  let F := fun μ U => O U * J p μ α U - O U * J (p - unitStep μ) μ α U
  have hf : ∀ μ, Readable β c (F μ) := fun μ => (hi p μ).sub (hi _ μ)
  have he : (fun U => O U * divergence J p α U) = fun U => ∑ μ, F μ U := by
    funext U
    simp only [divergence,F,Finset.mul_sum,mul_sub]
  rw [pair,he,expect_sum hf]
  exact ⟨readable_sum hf,Finset.sum_congr rfl fun μ _ => expect_sub (hi p μ) (hi _ μ)⟩

theorem balance (ho : Smooth O) (hj : Admissible J) (β : ℝ) (hc : IsCutoff c)
    (p : Lattice N) (α : Fin 4) :
    Readable β c (fun U => O U * remainder β hc J p α U) ∧
    expectation β c (variation β p α O) =
      (β/4:ℂ) * (∑ μ, (pair β c O (J p μ α) - pair β c O (J (p - unitStep μ) μ α))) +
        pair β c O (remainder β hc J p α) := by
  obtain ⟨hi,he⟩ := response_identity ho β hc p α
  obtain ⟨hd,he'⟩ := current_term ho hj β hc p α
  have hr : (fun U => O U * remainder β hc J p α U) =
      fun U => O U * force β hc p α U - (β/4:ℂ) • (O U * divergence J p α U) := by
    funext U
    rw [remainder,mul_sub,mul_smul_comm]
  rw [hr,he,← he',pair,pair,hr,expect_sub hi (hd.scale _),expect_scale]
  exact ⟨hi.sub (hd.scale _),by abel⟩

end ChargeLimit.LatticeWard
