import ChargeLimit.BridgeAction

/-! Recover the vacuum obstruction from the single-current
comparison on compact words. The Step 28 existence theorem
has not yet been invoked. -/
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

include e ha b p h c

theorem expectation (o : Bool) (i : Fin 2) (hl : CompactWord l) :
    ∀ᶠ m in atTop, ⟪T.vacuum,(δ ((source (kinBase W) c o i).J standard m)
      (product T l) (sign (Physical.grade l)) (vacuum (kinBase W)):T.H)⟫_ℂ = 0 := by
  have hv : Linked C (Gaps.variation q (!o) i) (e.map T.vacuum) 0 := by
    rw [e.empty ha]
    exact (V.kernel b p _).mp Ω.fixed (!o) i
  filter_upwards [e.compact ha b p h c o i hl] with m hm
  have he := (Gaps.Expression.charge o i).move b p hv hm
  rw [inner_zero_left,e.map.inner_map_map] at he
  exact he.symm

lemma odd (o : Bool) (i : Fin 2) {F : Test → Op T} (hf : OddForm T F)
    {f : Test} (hc : HasCompactSupport (⇑f)) :
    ∀ᶠ m in atTop, ⟪T.vacuum,(δ ((source (kinBase W) c o i).J standard m)
      (F f) (-1) (vacuum (kinBase W)):T.H)⟫_ℂ = 0 := by
  induction hf generalizing f with
  | zero => simp
  | field a hp =>
    have hl : CompactWord [(a,f)] := by
      intro v hv
      rw [List.mem_singleton] at hv
      exact hv.symm ▸ hc
    simpa [product,Physical.grade,sign,hp] using e.expectation ha b p h c o i hl
  | add _ _ h1 h2 =>
    filter_upwards [h1 hc,h2 hc] with m he hg
    rw [δ_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right,he,hg,add_zero]
  | smul a _ ih =>
    filter_upwards [ih hc] with m hm
    rw [δ_scale,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,hm,mul_zero]
  | conj _ ih =>
    exact ih (by change IsCompact (tsupport (mirror f)); rw [mirror_support]; exact hc)

theorem reading (i : Fin 2) :
    Cells.reading (currents (kinBase W) z y i) (kinBase W) = 0 := by
  let P := currents (kinBase W) z y i
  obtain ⟨m,hm,hn⟩ := ((e.odd ha b p h c true i P.oddStar
    (Cells.tile_compact standard)).and (eventually_ge_atTop 11)).exists
  have hs : (source (kinBase W) c true i).J standard m = P.left (standard m) := rfl
  have he (B : Op T) : (-1:ℂ) • B = -B := by
    ext1 x
    rw [LinearMap.smul_apply,LinearMap.neg_apply,neg_one_smul]
  rw [hs,δ,he,sub_neg_eq_add,add_comm] at hm
  rw [← Cells.reference_plateau P (kinBase W) hn,P.anticommutator,hm,Complex.zero_re]

theorem trace : Cells.trace (kinBase W) z y = 0 :=
  (Cells.trace_zero _ _ _).mpr (e.reading ha b p h c)

end Placement
end ChargeLimit.Heat.Bridge
