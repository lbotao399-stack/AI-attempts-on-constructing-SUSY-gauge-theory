import ChargeLimit.GSLimit

/-! Finite-amplitude step scaling and a single simultaneous existence theorem with no choice of derivative in the observations. -/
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

theorem Window.step (hw : Window m ε δ) (e : i ≠ j) (hm : 0 < m)
    (he : Tendsto ε atTop (𝓝 0)) (ha : 0 < a₀)
    (hn : Tendsto (fun x => (P x).val) L atTop)
    (hp : Tendsto (fun x => (S x).val) L atTop)
    (h : Tendsto (fun x => ((S x).val:ℝ) / (P x).val) L (𝓝 a₀))
    (ht : Inside δ P τ L) (hs : Inside δ S σ L) :
    Tendsto (fun x => gauge (S x) i j m (σ x) - gauge (P x) i j m (τ x))
        L (𝓝 (beta * Real.log a₀)) ∧
    Tendsto (fun x => joint (S x) i j m (σ x) - joint (P x) i j m (τ x))
        L (𝓝 ((-3 / Real.pi^2) * Real.log a₀)) :=
  ⟨FiniteScreen.compare ha h (hw.gauge_limit e hm he hp hs) (hw.gauge_limit e hm he hn ht),
   FiniteScreen.compare ha h (hw.joint_limit e hm he hp hs) (hw.joint_limit e hm he hn ht)⟩

theorem experiment (hm : 0 < m) :
    ∃ δ : ℕ+ → ℝ, (∀ N, 0 < δ N ∧ δ N ≤ ((N.val:ℝ)^4)⁻¹) ∧
      ∀ i j : Fin 4, i ≠ j → ∀ τ : ℕ+ → ℝ, (∀ᶠ N in atTop, 0 < |τ N| ∧ |τ N| ≤ δ N) →
        (∀ᶠ N in atTop, Regular N i j m (τ N)) ∧
        Tendsto (fun N => gauge N i j m (τ N) - beta * Real.log N.val) atTop
          (𝓝 (Holonomy.constant i j m)) ∧
        Tendsto (fun N => joint N i j m (τ N) - (-3 / Real.pi^2) * Real.log N.val) atTop
          (𝓝 (Holonomy.constant i j m + FiniteScreen.finitePart i j)) := by
  have he : Tendsto (fun N : ℕ+ => (N.val:ℝ)⁻¹) atTop (𝓝 0) :=
    FiniteScreen.real_top.inv_tendsto_atTop
  obtain ⟨δ,hw⟩ := width (ε:=fun N => (N.val:ℝ)⁻¹) hm
    (fun N => inv_pos.mpr (FiniteScreen.period_pos N))
  refine ⟨δ,fun N => ⟨hw.pos N,hw.small N⟩,?_⟩
  intro i j e τ ht
  exact ⟨(hw.eventual e FiniteScreen.nat_top (τ:=τ) ht).mono fun _ h => h.1,
    hw.gauge_limit e hm he FiniteScreen.nat_top ht,
    hw.joint_limit e hm he FiniteScreen.nat_top ht⟩

end ChargeLimit.VectorLoop.Secant
