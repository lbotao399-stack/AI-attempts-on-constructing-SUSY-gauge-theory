import ChargeLimit.WardSum

/-! Current changes at fixed measure and fixed variation. The
remainder itself contains the full link force. Only its product
with the density needs to be integrable. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}

abbrev Current (N : ℕ+) := Lattice N → Fin 4 → Fin 4 → Observable N

def Admissible (J : Current N) := ∀ p μ α, Tame (J p μ α)

def divergence (J : Current N) (p : Lattice N) (α : Fin 4) : Observable N :=
  fun U => ∑ μ, (J p μ α U - J (p - unitStep μ) μ α U)

def force (β : ℝ) (hc : IsCutoff c) (p : Lattice N) (α : Fin 4) : Observable N :=
  Paper.response (opposite N) (wilsonFamily N β hc) β p α

def remainder (β : ℝ) (hc : IsCutoff c) (J : Current N) (p : Lattice N) (α : Fin 4) :
    Observable N := fun U => force β hc p α U - (β/4:ℂ) • divergence J p α U

lemma original (β : ℝ) (hc : IsCutoff c) (p : Lattice N) (α : Fin 4) :
    remainder β hc Paper.current p α = Paper.breaking β (wilsonFamily N β hc) p α := rfl

lemma original_admissible (N : ℕ+) : Admissible (Paper.current (N:=N)) :=
  fun _ _ _ => (current_smooth _ _ _).tame

theorem change (β : ℝ) (hc : IsCutoff c) (J K : Current N) (p : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :
    remainder β hc J p α U = remainder β hc K p α U -
      (β/4:ℂ) • divergence (J - K) p α U := by
  have he : divergence (J-K) p α U = divergence J p α U - divergence K p α U := by
    simp only [divergence,Pi.sub_apply,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  rw [he,smul_sub,remainder,remainder]
  abel

theorem response_identity (ho : Smooth O) (β : ℝ) (hc : IsCutoff c) (p : Lattice N)
    (α : Fin 4) :
    Readable β c (fun U => O U * force β hc p α U) ∧
    expectation β c (variation β p α O) =
      expectation β c (fun U => O U * force β hc p α U) := by
  obtain ⟨_,hi,he⟩ := variation_identity (opposite N) (wilsonFamily N β hc)
    (wilson_smooth β hc) ho (fun s a x α β => shift_smooth s a x α β) β p α
  exact ⟨hi,congrArg (· / latticeIntegral (N:=N) β c (fun _ => 1)) he⟩

end ChargeLimit.LatticeWard
