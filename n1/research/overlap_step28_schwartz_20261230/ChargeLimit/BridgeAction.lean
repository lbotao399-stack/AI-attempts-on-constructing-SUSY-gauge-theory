import ChargeLimit.BridgeEmbedding

/-! Interpret the positive-gap comparisons on a cyclic
realization, including the precise momentum convention. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
variable {C : Carrier G} {V : Evolution C S} {A : Rows V.flow} {Ω : UnitEnd V.flow}
namespace Placement
variable (e : Placement W V A Ω) (ha : Reflected A)
variable (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable (h : SingleFlux S C V A Ω q z y) (c : conserved T z y)

include ha in
theorem momentum (μ : Fin 4) (u v : T.domain) :
    V.weakMomentum μ (e.map u) (e.map v) = ⟪(u:T.H),T.momentum μ v⟫_ℂ := by
  have hf : (fun r => ⟪e.map u,V.orbit μ (e.map v) r⟫_ℂ) =
      fun r => ⟪(u:T.H),Physical.orbit T μ v r⟫_ℂ := by
    funext r
    rw [Evolution.orbit,← e.translates ha,e.map.inner_map_map]
    rfl
  have hd : HasDerivAt (Physical.orbit T μ v) (deriv (Physical.orbit T μ v) 0) 0 :=
    (W.momentum_domain μ _ v.property).hasDerivAt
  have he := (hasDerivAt_const (0:ℝ) (u:T.H)).inner ℂ hd
  rw [inner_zero_left,add_zero] at he
  rw [Evolution.weakMomentum,hf,he.deriv,QuantumTheory.momentum,inner_smul_right]
  rfl

include e b p ha h

theorem compact (o : Bool) (i : Fin 2) (hl : CompactWord l) :
    ∀ᶠ m in atTop, Linked C (Gaps.variation q o i) (e.map (vec (kinBase W) l))
      (e.map (δ ((source (kinBase W) c o i).J standard m) (product T l)
        (sign (Physical.grade l)) (vacuum (kinBase W)))) := by
  obtain ⟨n,hn,hg⟩ := h.graph b p ha o i hl
  rw [← e.realize,← e.realize,evaluation_ket,response_eval _ c] at hg
  filter_upwards [stable (kinBase W) (source (kinBase W) c o i) hn] with m hm
  rw [← hm]
  exact hg

end Placement
end ChargeLimit.Heat.Bridge
