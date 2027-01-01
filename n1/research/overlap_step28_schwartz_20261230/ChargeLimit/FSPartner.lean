import ChargeLimit.FSConstant
import ChargeLimit.MIDPaired

/-! Stability of the finite subtraction for the two integrated densities and for independent changes of period. -/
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
open HardStep (matter identity)
variable {α : Type} {l : Filter α} {n m : α → ℕ+} {a : ℝ}
variable {b d : α → ℝ} {c g : α → SU2 → ℝ}

theorem partner (e : i ≠ j) {α : Type} {l : Filter α} {n : α → ℕ+} {b : α → ℝ}
    {a : α → SU2 → ℝ} (hn : Tendsto (fun y => (n y).val) l atTop)
    (hc : ∀ᶠ y in l, IsCutoff (a y)) (hb : ∀ᶠ y in l, 0 < b y) :
    Tendsto (fun y => matter (b y) (a y) i j (n y) - 2/(3 * Real.pi^2) * Real.log (n y).val)
      l (𝓝 (finitePart i j)) := by
  apply (constant e hn (fun y => opposite (n y))).congr'
  filter_upwards [hc,hb] with y ha h
  rw [identity ha h]

theorem compare {f g : α → ℝ} {B V : ℝ} (ha : 0 < a)
    (h : Tendsto (fun y => ((m y).val:ℝ) / (n y).val) l (𝓝 a))
    (hf : Tendsto (fun y => f y - B * Real.log (m y).val) l (𝓝 V))
    (hg : Tendsto (fun y => g y - B * Real.log (n y).val) l (𝓝 V)) :
    Tendsto (fun y => f y - g y) l (𝓝 (B * Real.log a)) := by
  have ht := (hf.sub hg).add ((h.log ha.ne').const_mul B)
  rw [sub_self,zero_add] at ht
  refine ht.congr (fun y => ?_)
  have hn : (0:ℝ) < (n y).val := by exact_mod_cast (n y).pos
  have hm : (0:ℝ) < (m y).val := by exact_mod_cast (m y).pos
  rw [Real.log_div hm.ne' hn.ne']
  ring

theorem partner_step (e : i ≠ j) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hm : Tendsto (fun y => (m y).val) l atTop)
    (h : Tendsto (fun y => ((m y).val:ℝ) / (n y).val) l (𝓝 a))
    (hc : ∀ᶠ y in l, IsCutoff (c y)) (hb : ∀ᶠ y in l, 0 < b y)
    (hg : ∀ᶠ y in l, IsCutoff (g y)) (hd : ∀ᶠ y in l, 0 < d y) :
    Tendsto (fun y => matter (d y) (g y) i j (m y) - matter (b y) (c y) i j (n y))
      l (𝓝 (2/(3 * Real.pi^2) * Real.log a)) :=
  compare ha h (partner e hm hg hd) (partner e hn hc hb)

end ChargeLimit.FiniteScreen
