import TargetProductPeriods.MarkedLimit
import TargetProductPeriods.WeightOrder

/-! Obtain normalized joint limits and compensated marked limits before identifying any continuum theory. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : Path c N a β Z} {w : ℕ → ℕ → ℂ} {Δ : ℕ → ℂ}

theorem factor_marked (r : Regulator) (hc : IsCutoff c) (l : Fin k → Paper.Field)
    (u : Factors k) (s : ℂ) :
    (s * vacuumIntegral r c) * physicalWord r c l (fun i => u i) =
      s * markedIntegral r c l u := by
  have hd : vacuumIntegral r c ≠ 0 := partition_ne r.size r.beta hc
  change s * vacuumIntegral r c * (markedIntegral r c l u / vacuumIntegral r c) = _
  rw [mul_assoc,mul_div_cancel₀ _ hd]

def CompensatedLimits (P : Path c N a β Z) (w : ℕ → ℕ → ℂ) (Δ : ℕ → ℂ)
    (φ : ℕ → ℕ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (D : Box k), Separated D →
    ∀ᶠ m in atTop, ∀ u : Factors k, InBox u D → ∃ z : ℂ,
      Tendsto (fun n => physicalWord (P.cell m (φ n)) c l (fun i => u i)) atTop (𝓝 z) ∧
      Tendsto (fun n => w m (φ n) * markedIntegral (P.cell m (φ n)) c l u)
        atTop (𝓝 (Δ m * z))

theorem joint_compact (P : Path c N a β Z) (hs : CenteredRows N c)
    (h : VacuumLimit P w Δ) (B : WeightedOrders P w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      CompensatedLimits P w Δ φ := by
  obtain ⟨φ,hφ,H⟩ := ((marked_orders_iff P hs).mp (B.marked h)).compact
  refine ⟨φ,hφ,H,?_⟩
  intro k l D hD
  filter_upwards [H k l _ (isCompact_univ_pi hD.compact) hD.ordered,
    P.box_images hD,h] with m hm he hv
  intro u hu
  obtain ⟨z,hz⟩ := hm _ (hu.on_rectangle hD)
  have hp : Tendsto (fun n => physicalWord (P.cell m (φ n)) c l (fun i => u i)) atTop (𝓝 z) :=
    hz.congr' ((hφ.tendsto_atTop.eventually he).mono fun n hn => (hn u hu l).symm)
  exact ⟨z,hp,((hv.2.comp hφ.tendsto_atTop).mul hp).congr'
    (Eventually.of_forall fun _ => factor_marked _ P.cutoff _ u _)⟩

end
end TargetReconstruction.UniformOrder
