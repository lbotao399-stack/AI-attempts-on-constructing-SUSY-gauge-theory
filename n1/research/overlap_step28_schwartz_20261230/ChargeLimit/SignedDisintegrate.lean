import ChargeLimit.SignedGlobal
import ChargeLimit.SignedLaw

/-! Disintegrate the original signed test over the nonnegative normalized massless marginal. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Dispersion (probe)
variable (hc : IsCutoff c) (u : Component N → ℂ) (v w : ℂ) (x : Lattice N) (α : Fin 4)

def observable (β : ℝ) (V : GaugeField N) :=
  averageC β c (fun U => probe u (Tree.response β hc v w x α U)) V

lemma weighted_mean {O : Equation.Mark N} (h : Tame (Equation.weight (wilsonFamily N β hc) O))
    (hi : TreeHaar.Invariant O) (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (Push.W (wilsonFamily N β hc) O V) =
      (TreeHaar.density β c V : ℂ) * averageC β c (fun U => φ (O U)) V := by
  rw [Push.W,TreeHaar.fixed_mean h (hi.weight _) V]
  have he (F : Space N) :
      φ (Equation.weight (wilsonFamily N β hc) O (fill V F)) =
        Model.product β c (fun U => φ (O U)) V F := by
    rw [Equation.weight,map_smul,smul_eq_mul]
    rfl
  simp only [he,averageC]
  by_cases hd : TreeHaar.density β c V = 0
  · have hn (F : Space N) : wilsonWeight β c (fill V F) = 0 := by
      apply le_antisymm _ ((wilsonFamily N β hc).nonneg _)
      by_contra! hp
      have hh := (TreeHaar.exists_positive β hc V).mpr ⟨_,TreeHaar.product V F,hp⟩
      exact hh.ne' hd
    simp [Model.product,hn]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)]

theorem disintegrate (hb : β ≠ 0) (V : GaugeField N) :
    reduced hc u v w x α β V =
      ((density β c V:ℂ) * observable hc u v w x α β V) * massIntegral N := by
  have he := orientation β hc V
  rw [partition_eq] at he
  rw [reduced,weighted_mean hc (tame hc hb v w x α) (TreeHaar.response hc v w x α) V (probe u)]
  unfold observable
  linear_combination (averageC β c (fun U => probe u (Tree.response β hc v w x α U)) V) * he

theorem weighted_integrable (hb : β ≠ 0) :
    Integrable (fun V => (density β c V:ℂ) * observable hc u v w x α β V) (gaugeMeasure N) := by
  apply ((coarse_integrable hc u v w x α hb).div_const (massIntegral N)).congr
  exact Eventually.of_forall fun V => by
    simp only [disintegrate hc u v w x α hb,mul_div_cancel_right₀ _ mass_ne]

theorem expectation_eq (hb : β ≠ 0) :
    expectation β c (insert u (Tree.response β hc v w x α)) =
      (∫ V, (density β c V:ℂ) * observable hc u v w x α β V ∂gaugeMeasure N) /
      (↑(∫ V, density β c V ∂gaugeMeasure N) : ℂ) := by
  rw [full hc u v w x α hb]
  simp only [disintegrate hc u v w x α hb,orientation β hc,integral_mul_const,
    integral_complex_ofReal,mul_div_mul_right _ _ mass_ne]

end Signed

end ChargeLimit.Thermal
