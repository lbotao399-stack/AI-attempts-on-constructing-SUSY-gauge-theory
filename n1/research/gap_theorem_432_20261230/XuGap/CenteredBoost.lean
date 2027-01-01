import XuGap.AngularBoost
import XuGap.CenterSum

/-!
# Xu C.2. Uniform centered point bounds from the angular estimates

The parameters range over arbitrary choices of scale, energy
and field in the indicated uniform family. Only at the last step
sum the transfers in an individual vacuum sector.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

variable [CompleteSpace H] {α : Type*} {T : α → VacuumTranslations H}
  {E : α → EnergyPieces D H} {F : ∀ p, PointForm (E p)}
  {m n : ℕ} {e : α → ℝ} {j q : ℝ}
  {A : α → SpinSlots m n →ₗ[ℂ] Momentum → H →L[ℂ] H}

abbrev RelativeTransfer (e : α → ℝ) := {p : α × ℝ // 0 < p.2 ∧ p.2 ≤ e p.1}

theorem uniform_centered (he : ∀ p, 0 < e p) (hq : 0 < q) (X : SpinSlots m n)
    (a : ∀ p, CenteredBand (T p) (F p) (A p X)) (S : ∀ p, TransferBand (e p) (A p X))
    (h : ∃ C : ℝ, ∀ p : RelativeTransfer e,
      ‖shellRead centerRing.test p.val.2 (A p.val.1 X)‖ ≤
        C * ((e p.val.1)^(j+1) * (p.val.2/e p.val.1)^q)) :
    ∃ M : ℝ, ∀ p, ‖A p X 0‖ ≤ M * (e p)^(j+1) ∧
      Tendsto (fun i => shellRead centerTest.test (shrinkingTransfer (e p) i) (A p X))
        atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C / (1-(1/4:ℝ)^q),fun p => ?_⟩
  have b (τ : ℝ) (ht : 0 < τ) (hτ : τ ≤ e p) :
      ‖shellRead centerRing.test τ (A p X)‖ ≤ C*(e p)^(j+1)*(τ/e p)^q := by
    rw [mul_assoc]
    exact hC ⟨(p,τ),ht,hτ⟩
  obtain ⟨ht,hb⟩ := (a p).sum (S p) (he p) hq b
  rw [div_mul_eq_mul_div]
  exact ⟨hb,ht⟩

theorem even_centered (he : ∀ p, 0 < e p) (he' : ∀ p, e p ≤ 1)
    (ha : ∀ p X, RegularBand (A p X)) (h : EvenDirections A e j) (X : SpinSlots m n)
    (a : ∀ p, CenteredBand (T p) (F p) (A p X)) (S : ∀ p, TransferBand (e p) (A p X)) :
    ∃ M : ℝ, ∀ p, ‖A p X 0‖ ≤ M * (e p)^(j+1) ∧
      Tendsto (fun i => shellRead centerTest.test (shrinkingTransfer (e p) i) (A p X))
        atTop (𝓝 0) := by
  apply uniform_centered he (by norm_num : (0:ℝ) < 1/2) X a S
  have h' : EvenDirections (fun p : RelativeTransfer e => A p.val.1)
      (fun p => e p.val.1) j := by
    intro z
    obtain ⟨K,hK⟩ := h z
    exact ⟨K,fun p => hK _⟩
  simp_rw [← Real.sqrt_eq_rpow]
  exact even_angular (fun p => he p.val.1) (fun p => he' p.val.1)
    (τ := fun p : RelativeTransfer e => p.val.2) (fun p => p.prop.1) (fun p => ha p.val.1)
    h' centerRing_zero (by norm_num : (0:ℝ) < 8) (fun _ => centerRing_bound) X

end XuGap
