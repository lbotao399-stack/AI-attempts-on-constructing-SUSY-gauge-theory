import XuGap.SeparatedTests
import Mathlib.Analysis.NormedSpace.Connected

/-! A zero derivative on the punctured four-ball fixes every
separated radius and direction from one nonzero sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

def diagonal (x : Momentum) : SitePair := (x,-x)

theorem diagonal_small {r : ℝ} {x : Momentum} (hx : x ≠ 0) (h : ‖x‖ < r) :
    separatedAt r (diagonal x) := by
  refine ⟨by simpa [diagonal,Prod.norm_def] using h,?_⟩
  exact fun he => hx ((smul_right_injective (M:=Momentum) (by norm_num : (2:ℝ) ≠ 0))
    (by change (2:ℝ) • x = (2:ℝ) • (0:Momentum); rw [two_smul,smul_zero]; exact eq_neg_iff_add_eq_zero.mp he))

theorem punctured {r : ℝ} (hr : 0 < r) (f : Momentum → ℂ)
    (h : ∀ y, y ≠ 0 → ‖y‖ < r → HasFDerivAt f (0 : Momentum →L[ℝ] ℂ) y)
    {x y : Momentum} (hx : x ≠ 0) (hx' : ‖x‖ < r) (hy : y ≠ 0) (hy' : ‖y‖ < r) :
    f x = f y := by
  let g := fun z : Momentum => (r / (1+‖z‖)) • z
  have hz : ∀ z ∈ ({0}ᶜ : Set Momentum), HasFDerivAt (f ∘ g) (0 : Momentum →L[ℝ] ℂ) z := by
    intro z hn
    change z ≠ 0 at hn
    have hp : 0 < 1+‖z‖ := by positivity
    have h₁ : DifferentiableAt ℝ (fun _ : Momentum => r) z := differentiableAt_const _
    have h₂ : DifferentiableAt ℝ (fun _ : Momentum => (1:ℝ)) z := differentiableAt_const _
    have h₃ : DifferentiableAt ℝ id z := differentiableAt_id
    have h₄ : DifferentiableAt ℝ (fun z => 1+‖z‖) z := h₂.add (h₃.norm ℝ hn)
    have h₅ : DifferentiableAt ℝ (fun z => r/(1+‖z‖)) z := by
      simp only [div_eq_mul_inv]
      exact h₁.mul (h₄.inv hp.ne')
    have hg : DifferentiableAt ℝ g z := h₅.smul h₃
    have ht : ‖g z‖ < r := by
      unfold g
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r / (1+‖z‖)),
        div_mul_eq_mul_div,div_lt_iff₀ hp]
      linarith
    simpa using (h (g z) (smul_ne_zero (div_pos hr hp).ne' hn) ht).comp z hg.hasFDerivAt
  have hd : 1 < Module.rank ℝ Momentum := by
    rw [←Module.finrank_eq_rank]
    simp [Momentum,finrank_euclideanSpace]
  have hf : ∀ {a b : Momentum}, a ∈ ({0}ᶜ : Set Momentum) → b ∈ ({0}ᶜ : Set Momentum) →
      (f ∘ g) a = (f ∘ g) b :=
    (isClosed_singleton (X:=Momentum) (x:=0)).isOpen_compl.is_const_of_fderiv_eq_zero
    (isPathConnected_compl_singleton_of_one_lt_rank hd 0).isConnected.isPreconnected
    (fun z hn => (hz z hn).differentiableAt.differentiableWithinAt)
    (fun z hn => (hz z hn).fderiv)
  have inv (v : Momentum) (hv : v ≠ 0) (hl : ‖v‖ < r) :
      ∃ u ∈ ({0}ᶜ : Set Momentum), g u = v := by
    have ht := sub_pos.mpr hl
    refine ⟨(r-‖v‖)⁻¹ • v,smul_ne_zero (inv_pos.mpr ht).ne' hv,?_⟩
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,smul_smul]
    have he : r / (1+(r-‖v‖)⁻¹*‖v‖)*(r-‖v‖)⁻¹ = 1 := by
      field_simp
    rw [he,one_smul]
  obtain ⟨u,hu,rfl⟩ := inv x hx hx'
  obtain ⟨v,hv,rfl⟩ := inv y hy hy'
  exact hf hu hv

#print axioms XuGap.SelectedSector.diagonal
#print axioms XuGap.SelectedSector.diagonal_small
#print axioms XuGap.SelectedSector.punctured
end XuGap.SelectedSector
