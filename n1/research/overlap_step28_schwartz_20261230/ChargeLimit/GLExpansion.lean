import ChargeLimit.GLBandIntegral
import ChargeLimit.GLSoftIntegral

/-! The finite part of the physical Brillouin integral with convergence rate inverse L. -/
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

def reference (i j : Fin 4) (L : ℝ) := (∫ x in zone, raw i j L x) / zoneVolume

def finitePart (i j : Fin 4) :=
  ((∫ x in zone, hard (profile i j) x) + (∫ x, soft i j x) + (∫ x in zone, edge i j x)) /
    zoneVolume

theorem assemble (e : i ≠ j) (hp : Estimates (profile i j) C) (hL : 1 ≤ L) :
    (∫ x in zone, raw i j L x) = (∫ x in zone, approx (profile i j) L x) +
      (∫ x in zone, scaled L (soft i j) x) + zoneVolume * (beta * Real.log L) +
      (∫ x in zone, edge i j x) := by
  have hl := zero_lt_one.trans_le hL
  have h₁ := approx_int i j hl
  have h₂ : IntegrableOn (scaled L (soft i j)) zone := (scaled_int (soft_int e hp) hl).integrableOn
  have h₃ : IntegrableOn (scaled L (band i j L)) zone := (band_int hl i j).integrableOn
  have ha : IntegrableOn (fun x => approx (profile i j) L x + scaled L (soft i j) x)
      zone := h₁.add h₂
  have hb : IntegrableOn (fun x => approx (profile i j) L x + scaled L (soft i j) x +
      scaled L (band i j L) x) zone := ha.add h₃
  simp only [separate i j hL]
  rw [integral_add hb (edge_int i j),integral_add ha h₃,integral_add h₁ h₂,band_integral e hL]

lemma expansion_bound (e : i ≠ j) (hp : Estimates (profile i j) C) (hL : 1 ≤ L) :
    |reference i j L - (beta * Real.log L + finitePart i j)| ≤
      (3*C*size/zoneVolume)/L := by
  have hz := volume_pos
  have hl := zero_lt_one.trans_le hL
  have hs := abs_add_le _ _ |>.trans (add_le_add (hard_integral hp hL) (soft_integral e hp hL))
  rw [reference,finitePart,assemble e hp hL]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hs hz.le).trans_eq ?_)
  · conv_rhs => rw [← abs_of_pos hz,← abs_div]
    congr 1
    field_simp
    ring
  field_simp
  ring

end ChargeLimit.VectorLoop
