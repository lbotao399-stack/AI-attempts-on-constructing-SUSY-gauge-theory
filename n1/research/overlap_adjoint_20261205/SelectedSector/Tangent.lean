import SelectedSector.PositiveRead

/-! Saturation of the leading coefficient of the vacuum-line cost
recovers its signed first variation from integer probes alone. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000



theorem tangent_zero {r b : ℝ} (h : ∀ t : ℤ, t * r ≤ b) : r = 0 := by
  have one {x : ℝ} (a : ∀ t : ℤ, t * x ≤ b) : x ≤ 0 := by
    by_contra! hx
    obtain ⟨n,hn⟩ := exists_int_gt (b / x)
    exact (not_lt_of_ge (a n)) ((div_lt_iff₀ hx).mp hn)
  exact le_antisymm (one h) (neg_nonpos.mp (one fun n => by simpa using h (-n)))

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}

theorem tangent {a b x : Λ → ℝ} {A B X : ℝ}
    (ha : Integrable a μ) (he : (∫ l, a l ∂μ) = A)
    (h : ∀ n : ℤ, Integrable (fun l => (n:ℝ)^2 * a l + 2 * n * x l + b l) μ ∧
      (∫ l, (n:ℝ)^2 * a l + 2 * n * x l + b l ∂μ) ≤ (n:ℝ)^2 * A + 2 * n * X + B) :
    Integrable x μ ∧ (∫ l, x l ∂μ) = X := by
  have hb : Integrable b μ := by simpa using (h 0).1
  have hx : Integrable x μ := by
    have h₁ : Integrable (fun l => a l + 2 * x l + b l) μ := by simpa using (h 1).1
    have h₂ := ((h₁.sub hb).sub ha).const_mul (1/2 : ℝ)
    convert h₂ using 1
    ext l
    simp only [Pi.sub_apply]
    ring
  have h₃ (n : ℤ) : (n:ℝ) * (2 * ((∫ l, x l ∂μ) - X)) ≤ B - ∫ l, b l ∂μ := by
    have e := (h n).2
    have hj : Integrable (fun l => (n:ℝ)^2 * a l + 2 * n * x l) μ :=
      (ha.const_mul _).add (hx.const_mul _)
    rw [integral_add hj hb,
      integral_add (ha.const_mul _) (hx.const_mul _),integral_const_mul,
      integral_const_mul,he] at e
    linarith
  exact ⟨hx,by linarith [tangent_zero h₃]⟩

#print axioms XuGap.SelectedSector.tangent_zero
#print axioms XuGap.SelectedSector.tangent
end XuGap.SelectedSector
