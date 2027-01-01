import ChargeLimit.FSPartner
import ChargeLimit.MIDLimit

/-! Transfer to an actual nonzero probe, with a removable value allowed at zero and no temperature growth condition. -/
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
open HardStep (matter experiment)
open Screening (wilsonCost)
variable {w : SU2 → ℝ} {τ σ : α → ℝ} {β : ℝ}

theorem amplitude (hc : IsCutoff w) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, 0 < b y)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0)) :
    Tendsto (fun y => experiment (b y) w i j (n y) (τ y) - 2/(3*Real.pi^2)*Real.log (n y).val)
      l (𝓝 (finitePart i j)) := by
  obtain ⟨δ,K,hd,_,h⟩ := HardStep.measured_error hc
  have ht' := HardStep.amplitude hn (ht.eventually (ge_mem_nhds zero_lt_one))
  have he : Tendsto (fun y => experiment (b y) w i j (n y) (τ y) - matter (b y) w i j (n y))
      l (𝓝 0) := by
    have hv := (ht.pow 2).const_mul K
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hv
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
    filter_upwards [hn.eventually (eventually_ge_atTop 4),hb,ht'.eventually (gt_mem_nhds hd)]
      with y h₁ h₂ h₃
    rw [Real.norm_eq_abs]
    exact h h₂ h₁ i j (τ y) h₃
  have hv := he.add (partner e hn (Eventually.of_forall fun _ => hc) hb)
  rw [zero_add] at hv
  exact hv.congr (fun y => by ring)

end ChargeLimit.FiniteScreen
