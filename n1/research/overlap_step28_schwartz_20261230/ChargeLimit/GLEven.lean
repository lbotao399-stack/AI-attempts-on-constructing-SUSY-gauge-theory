import ChargeLimit.GLPartial

/-! Mass reflection forces the first derivative to vanish, also after radial differentiation. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

lemma even_radial (hP : Regular P) (he : EvenMass P) : EvenMass (dr P) := by
  intro r h u hs
  have hn : Safe r (-h) u := hs.imp neg_ne_zero.mpr id
  rw [← (radial_deriv hP hn).deriv,← (radial_deriv hP hs).deriv]
  by_cases hh : h = 0
  · rw [hh,neg_zero]
  have hv : (fun s => P (s,-h,u)) = fun s => P (s,h,u) :=
    funext fun s => he s h u (Or.inl hh)
  rw [hv]

lemma zero_mass (hP : Regular P) (he : EvenMass P) (hs : Safe r 0 u) :
    dh P (r,0,u) = 0 := by
  have hb : ∀ t, Safe r t u := by
    intro t
    rcases hs with h|h
    · exact (h rfl).elim
    exact Or.inr h
  have hv : (fun s => P (r,(-1)*s,u)) = fun s => P (r,s,u) :=
    funext fun s => by rw [neg_one_mul,he r s u (hb s)]
  have hd := deriv_comp_mul_left (-1:ℝ) (fun t => P (r,t,u)) 0
  rw [hv,mul_zero,(mass_deriv hP hs).deriv,smul_eq_mul] at hd
  linarith

lemma slope_bound {f g : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Icc 0 t, |g s| ≤ C) :
    |f t - f 0| ≤ C * t := by
  have hd := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
    (f:=f) (C:=C) (fun x hx => (hf x hx).differentiableAt)
    (fun x hx => by rw [(hf x hx).deriv,Real.norm_eq_abs]; exact hb x hx)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [Real.norm_eq_abs,abs_of_nonneg ht] using hd

end ChargeLimit.VectorLoop
