import ChargeLimit.FSAssemble
import ChargeLimit.FSNormalization

/-! The massless overlap response has a single finite part for all AP seams and every diverging period sequence. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}
open Infrared (fractionOf scale beta)

def finitePart (i j : Fin 4) := -(subtraction i j) / scale

lemma normalized_eq (n : 4 ≤ N.val) (cut : Lattice N) (i j : Fin 4) :
    Screening.screening cut i j - beta * Real.log N.val =
      (-(mesh N^2 * Screening.vacuum cut i j + Annulus.charge * Real.log N.val) +
        Annulus.charge * ((1-fractionOf N) * Real.log N.val)) / (scale * fractionOf N) := by
  have h₁ := Infrared.scale_pos
  have h₂ : 0 < fractionOf N := lt_of_lt_of_le (by norm_num) (Infrared.fraction_bounds n).1
  rw [eq_div_iff (by positivity),mul_comm, mul_sub,Infrared.normalized n,← Infrared.beta_eq]
  ring

theorem constant (e : i ≠ j) {α : Type} {l : Filter α} {n : α → ℕ+}
    (hn : Tendsto (fun y => (n y).val) l atTop) (cut : ∀ y, Lattice (n y)) :
    Tendsto (fun y => Screening.screening (cut y) i j - 2/(3*Real.pi^2)*Real.log (n y).val)
      l (𝓝 (finitePart i j)) := by
  have hN : Tendsto n l atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    exact hn.eventually (eventually_ge_atTop N.val)
  have ht := (vacuum_limit e hn cut).neg.add ((log_vanish.comp hN).const_mul Annulus.charge)
  have hc := (cost_limit.comp hN).const_mul scale
  rw [mul_zero,add_zero] at ht
  rw [mul_one] at hc
  refine (ht.div hc Infrared.scale_pos.ne').congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 4)] with y hy
  exact (normalized_eq hy (cut y) i j).symm

end ChargeLimit.FiniteScreen
