import ChargeLimit.WardEndpoint
import ChargeLimit.WardGradient

/-! Pass the continued identity to the boundary before invoking
the operator laws. The only limits are the original Wightman
boundary limits of fixed product tests. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
variable (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field) (u : Input (k+1))

def insertion (W : IsWightman T) (a : Fin k → Paper.Field)
    (v : Input k) (j : Fin k) (μ : Fin 4) :=
  ⟪T.vacuum,(T.word (List.ofFn fun i => (a i,partials v j μ i))
    (Physical.vacuum (Physical.kin W)) : T.H)⟫_ℂ

theorem insertion_limit (W : IsWightman T) (a : Fin k → Paper.Field)
    (v : Input k) (j : Fin k) (μ : Fin 4) :
    Tendsto (shiftedTerm T a v j μ) atTop (𝓝 (insertion W a v j μ)) := by
  have he := (W.boundary a (partials v j μ)).2.comp node_tendsto
  refine he.congr' ?_
  filter_upwards with m
  change (∫ x, packet (partials v j μ) x * T.continued a (Paper.shifted (node m) x)) = _
  simp only [shiftedTerm,gradient]

def PacketTests (D : Data) :=
  ∀ m n, divergenceTest D (wickRows C) α l (u.probe m n) = 0

theorem boundary (W : IsWightman T) (h : PacketTests C α l u (sector T)) :
    (∑ μ, ∑ b, C μ α b * insertion W (append l b) u (Fin.last k) μ) = 0 := by
  have hl : Tendsto (fun m => ∑ μ, ∑ b, C μ α b *
      shiftedTerm T (append l b) u (Fin.last k) μ m) atTop
      (𝓝 (∑ μ, ∑ b, C μ α b * insertion W (append l b) u (Fin.last k) μ)) :=
    tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun b _ =>
      (insertion_limit W (append l b) u (Fin.last k) μ).const_mul (C μ α b)
  apply tendsto_nhds_unique hl
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun m =>
    (at_height C α l u W m (h m)).symm)

end ChargeLimit.LatticeWard
