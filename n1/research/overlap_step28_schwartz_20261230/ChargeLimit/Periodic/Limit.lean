import ChargeLimit.Periodic.Polynomial

/-! Take both limits together for an arbitrary nonzero schedule with |t|N³ tending to zero. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
variable {α : Type} {L : Filter α} {P S : α → ℕ+} {τ σ : α → ℝ} {a : ℝ}

lemma pass {f g : α → ℝ} {B D : ℝ}
    (ht : Tendsto (fun x => |τ x| * ((P x).val:ℝ)^3) L (𝓝 0))
    (he : ∀ᶠ x in L, |g x - f x| ≤ K*(|τ x| * ((P x).val:ℝ)^3)^2)
    (hf : Tendsto (fun x => f x - B * Real.log (P x).val) L (𝓝 D)) :
    Tendsto (fun x => g x - B * Real.log (P x).val) L (𝓝 D) := by
  have hh := (ht.pow 2).const_mul K
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  have hu : Tendsto (fun x => g x - f x) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he hh
  have hv := hu.add hf
  rw [zero_add] at hv
  exact hv.congr (fun _ => by ring)

theorem simultaneous (e : i ≠ j) (hm : 0 < m)
    (hn : Tendsto (fun x => (P x).val) L atTop) (hz : ∀ᶠ x in L, τ x ≠ 0)
    (ht : Tendsto (fun x => |τ x| * ((P x).val:ℝ)^3) L (𝓝 0)) :
    (∀ᶠ x in L, Secant.Regular (P x) i j m (τ x)) ∧
    Tendsto (fun x => Secant.gauge (P x) i j m (τ x) - beta * Real.log (P x).val)
      L (𝓝 (Holonomy.constant i j m)) ∧
    Tendsto (fun x => Secant.joint (P x) i j m (τ x) - (-3 / Real.pi^2) * Real.log (P x).val)
      L (𝓝 (Holonomy.constant i j m + FiniteScreen.finitePart i j)) := by
  obtain ⟨δ,K,hd,_,he⟩ := polynomial hm
  have hx := HardStep.amplitude hn (ht.eventually (ge_mem_nhds zero_lt_one))
  have hh := ((hn.eventually (eventually_ge_atTop 4)).and
    (hz.and (hx.eventually (gt_mem_nhds hd)))).mono fun _ h => he h.1 h.2.1 h.2.2 e
  exact ⟨hh.mono fun _ h => h.1,
    pass ht (hh.mono fun _ h => h.2.1) (Holonomy.gauge_limit e hm hn),
    pass ht (hh.mono fun _ h => h.2.2) (Holonomy.combined_limit e hm hn)⟩

end ChargeLimit.VectorLoop.WindowBound
