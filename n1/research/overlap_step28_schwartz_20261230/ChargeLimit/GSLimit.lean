import ChargeLimit.GSWidth

/-! Every choice of nonzero amplitudes in the common shrinking windows has the same finite part. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Secant

open Matrix
open Screening (Sites mesh mesh_pos)
open RealWave (R W G Q energy link corners waves)
variable {N : ℕ+} {i j a b k l : Fin 4} {c : Root}
  {x y : Lattice N} {h t m : ℝ} {f : Sites N} {s : Bool}
open Fluctuation (pf)
open HardStep (mode)
open BoxLaw (matterRatio)
open Thermal.Vacuum (logPf curvature secant)
variable {w : SU2 → ℝ}
variable {ε : ℕ+ → ℝ} {δ : ℕ+ → ℝ} {α : Type} {L : Filter α}
  {P S : α → ℕ+} {τ σ : α → ℝ} {a₀ : ℝ}

lemma transfer {f g : α → ℝ} {B V : ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hn : Tendsto (fun x => (P x).val) L atTop)
    (h : ∀ᶠ x in L, |g x - f x| < ε (P x))
    (hf : Tendsto (fun x => f x - B * Real.log (P x).val) L (𝓝 V)) :
    Tendsto (fun x => g x - B * Real.log (P x).val) L (𝓝 V) := by
  have hN : Tendsto P L atTop := Filter.tendsto_atTop.2 fun Q =>
    hn.eventually (eventually_ge_atTop Q.val)
  have ht : Tendsto (fun x => g x - f x) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (h.mono fun _ hy => hy.le) (he.comp hN)
  have hv := ht.add hf
  rw [zero_add] at hv
  exact hv.congr (fun _ => by ring)

theorem Window.gauge_limit (hw : Window m ε δ) (e : i ≠ j) (hm : 0 < m)
    (he : Tendsto ε atTop (𝓝 0)) (hn : Tendsto (fun x => (P x).val) L atTop)
    (ht : Inside δ P τ L) :
    Tendsto (fun x => gauge (P x) i j m (τ x) - beta * Real.log (P x).val)
      L (𝓝 (Holonomy.constant i j m)) :=
  transfer he hn ((hw.eventual e hn ht).mono fun _ h => h.2.1) (Holonomy.gauge_limit e hm hn)

theorem Window.joint_limit (hw : Window m ε δ) (e : i ≠ j) (hm : 0 < m)
    (he : Tendsto ε atTop (𝓝 0)) (hn : Tendsto (fun x => (P x).val) L atTop)
    (ht : Inside δ P τ L) :
    Tendsto (fun x => joint (P x) i j m (τ x) - (-3 / Real.pi^2) * Real.log (P x).val)
      L (𝓝 (Holonomy.constant i j m + FiniteScreen.finitePart i j)) :=
  transfer he hn ((hw.eventual e hn ht).mono fun _ h => h.2.2) (Holonomy.combined_limit e hm hn)

end ChargeLimit.VectorLoop.Secant
