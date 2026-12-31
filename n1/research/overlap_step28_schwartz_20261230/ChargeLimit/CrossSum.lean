import ChargeLimit.CrossJet

/-! Absolute estimates over an arbitrary set of components, factoring
out a common price before summing the coefficient kernel. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

variable {ι ν : Type}

lemma finite (S : Finset ι) {X : ι → Grassmann N} {b : ι → ℝ}
    (h : ∀ i, Cover (X i) (b i) ρ) :
    Cover (∑ i ∈ S, X i) (∑ i ∈ S, b i) ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Cover.zero (N:=N) (ρ:=ρ))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem single (S : Finset ι) {X : ι → Grassmann N} (a : ι → ℂ)
    (h : ∀ i, Cover (X i) b ρ) (hb : 0 ≤ b) (ha : ∑ i ∈ S, ‖a i‖ ≤ c) :
    Cover (∑ i ∈ S, a i • X i) (c*b) ρ := by
  have hh := finite S fun i => (h i).smul (a i)
  rw [← Finset.sum_mul] at hh
  exact hh.mono (mul_le_mul_of_nonneg_right ha hb)

theorem two (S : Finset ι) (T : Finset ν) {X : ι → ν → Grassmann N} (a : ι → ν → ℂ)
    (h : ∀ i j, Cover (X i j) b ρ) (hb : 0 ≤ b) (ha : ∑ i ∈ S, ∑ j ∈ T, ‖a i j‖ ≤ c) :
    Cover (∑ i ∈ S, ∑ j ∈ T, a i j • X i j) (c*b) ρ := by
  have hh := finite S fun i => finite T fun j => (h i j).smul (a i j)
  simp only [← Finset.sum_mul] at hh
  exact hh.mono (mul_le_mul_of_nonneg_right ha hb)

end ChargeLimit.Cross
