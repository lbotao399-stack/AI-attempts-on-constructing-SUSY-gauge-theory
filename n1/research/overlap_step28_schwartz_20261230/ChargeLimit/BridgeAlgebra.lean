import ChargeLimit.BridgeSchwartz

/-! The physical matrix elements satisfy the literal two
algebra clauses in the article. Both currents are first
identified as individual closed operators on each word. -/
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

variable {Q R : Charge T} (a : LimitPair (kinBase W) c Q R) (d : WordCore W)
include e ha b p h a d

theorem joint (v : T.domain) :
    Gaps.Joint C q (e.map v) (fun o i => e.map (cond o (Q i v) (R i v))) := by
  intro o i
  cases o
  · exact e.channel ha b p h c d (o := false) (i := i) (a.minus i) v
  · exact e.channel ha b p h c d (o := true) (i := i) (a.plus i) v

theorem algebra (i j : Fin 2) (u v : T.domain) :
    ⟪R i u,R j v⟫_ℂ + ⟪Q j u,Q i v⟫_ℂ =
      2 * ∑ μ, sigma μ i j * ⟪(u:T.H),T.momentum μ v⟫_ℂ := by
  have he := V.form_mixed b p (e.joint ha b p h c a d u) (e.joint ha b p h c a d v) i j
  simpa only [cond_true,cond_false,e.map.inner_map_map,e.momentum ha] using he

theorem algebra_zero (hn : Gaps.NoChiralFlux G q) (i j : Fin 2) (u v : T.domain) :
    ⟪R i u,Q j v⟫_ℂ + ⟪R j u,Q i v⟫_ℂ = 0 := by
  have he := Evolution.form_pure b p hn (e.joint ha b p h c a d u)
    (e.joint ha b p h c a d v) true i j
  simpa only [Bool.not_true,cond_true,cond_false,e.map.inner_map_map] using he

end Placement
end ChargeLimit.Heat.Bridge
