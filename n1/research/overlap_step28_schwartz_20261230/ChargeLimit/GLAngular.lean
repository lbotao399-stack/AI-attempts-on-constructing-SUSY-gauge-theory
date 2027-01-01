import ChargeLimit.GLNumerator
import ChargeLimit.AnnFourth

/-! Spherical integral and its exact normalization relative to the Brillouin volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord mixed region)

def density (i j : Fin 4) (u : Space) :=
  8 * (4 * coord 2 i u - 16 * Annulus.mixed i j u - 4 * radial u)

def unitDir (x : Space) := ‖x‖⁻¹ • x

lemma unit_norm (hx : ‖u‖ ≠ 0) : ‖unitDir u‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hx]

lemma leading_eq (i j : Fin 4) (hx : ‖u‖ ≠ 0) :
    leading i j (unitDir u) / ‖u‖^4 = density i j u := by
  simp only [density,leading,unitDir,coord,Annulus.mixed,radial,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma density_int (i j : Fin 4) (R : ℝ) : IntegrableOn (density i j) (region R) :=
  ((((Annulus.coord_int R i 2).const_mul 4).sub
    ((Annulus.mixed_int R i j).const_mul 16)).sub
    ((Annulus.radial_int R).const_mul 4)).const_mul 8

def beta := -11 / (3 * Real.pi^2)
def zoneVolume := (2*Real.pi)^4

lemma volume_pos : 0 < zoneVolume := by unfold zoneVolume; positivity

theorem angular (e : i ≠ j) (ht : 1 ≤ L) :
    (∫ u in region L, density i j u) = zoneVolume * (beta * Real.log L) := by
  have hi := (Annulus.coord_int L i 2).const_mul 4
  have hj := (Annulus.mixed_int L i j).const_mul 16
  have hk := (Annulus.radial_int L).const_mul 4
  have h₁ : IntegrableOn (fun x => 4 * coord 2 i x - 16 * Annulus.mixed i j x) (region L) := hi.sub hj
  unfold density
  rw [integral_const_mul,integral_sub h₁ hk,integral_sub hi hj]
  simp only [integral_const_mul,Annulus.fourth_mixed L e,Annulus.seconds,
    Annulus.radial_log ht,zoneVolume,beta]
  field_simp
  ring

end ChargeLimit.VectorLoop
