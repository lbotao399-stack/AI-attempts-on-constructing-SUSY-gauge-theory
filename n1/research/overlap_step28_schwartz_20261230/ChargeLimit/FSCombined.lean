import ChargeLimit.FSPartner
import ChargeLimit.GLTheorem

/-! A joint reference observable at matched scales. Its gauge term has a mass regulator and its massless Majorana term has genuine AP shifts. -/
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
variable {α : Type} {l : Filter α} {n m : α → ℕ+} {a : ℝ}
variable {b d : α → ℝ} {c g : α → SU2 → ℝ}

def total (cut : Lattice N) (i j : Fin 4) :=
  VectorLoop.reference i j N.val + Screening.screening cut i j

lemma beta_add : VectorLoop.beta + 2/(3 * Real.pi^2) = -3 / Real.pi^2 := by
  unfold VectorLoop.beta
  ring

theorem combined (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop) (cut : ∀ y, Lattice (n y)) :
    Tendsto (fun y => total (cut y) i j - (-3 / Real.pi^2) * Real.log (n y).val)
      l (𝓝 (VectorLoop.finitePart i j + finitePart i j)) := by
  have ht := (VectorLoop.subtracted_limit e).comp (tendsto_natCast_atTop_atTop.comp hn)
  refine (ht.add (constant e hn cut)).congr (fun y => ?_)
  simp only [Function.comp_apply,total,← beta_add]
  ring

theorem step (e : i ≠ j) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hm : Tendsto (fun y => (m y).val) l atTop)
    (h : Tendsto (fun y => ((m y).val:ℝ) / (n y).val) l (𝓝 a))
    (p : ∀ y, Lattice (m y)) (q : ∀ y, Lattice (n y)) :
    Tendsto (fun y => total (p y) i j - total (q y) i j)
      l (𝓝 ((-3 / Real.pi^2) * Real.log a)) :=
  compare ha h (combined e hm p) (combined e hn q)

theorem ap_step (e : i ≠ j) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hm : Tendsto (fun y => (m y).val) l atTop)
    (h : Tendsto (fun y => ((m y).val:ℝ) / (n y).val) l (𝓝 a))
    (p : ∀ y, Lattice (m y)) (q : ∀ y, Lattice (n y)) :
    Tendsto (fun y => Screening.screening (p y) i j - Screening.screening (q y) i j)
      l (𝓝 (2/(3*Real.pi^2) * Real.log a)) :=
  compare ha h (constant e hm p) (constant e hn q)

end ChargeLimit.FiniteScreen
