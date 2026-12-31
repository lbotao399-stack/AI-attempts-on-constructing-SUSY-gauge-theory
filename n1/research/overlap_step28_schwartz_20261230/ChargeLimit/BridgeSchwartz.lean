import ChargeLimit.BridgeAction

/-! Identification of the physical charges on compact
and on Schwartz words. Both vectors in a graph pair converge
strongly under truncation of the Schwartz functions. -/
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

include e ha b p h

lemma compact_link (a : Channel (kinBase W) (source (kinBase W) c o i)) (hl : CompactWord l) :
    Linked C (Gaps.variation q o i) (e.map (vec (kinBase W) l)) (e.map (a.q (vec (kinBase W) l))) := by
  obtain ⟨m,hm,hq⟩ := ((e.compact ha b p h c o i hl).and (a.strong.compact l hl)).exists
  rw [hq] at hm
  exact hm

theorem schwartz (a : Channel (kinBase W) (source (kinBase W) c o i)) (l : Word) :
    Linked C (Gaps.variation q o i) (e.map (vec (kinBase W) l)) (e.map (a.q (vec (kinBase W) l))) := by
  have ht := (e.map.continuous.tendsto _).comp (Channel.word_cuts (kinBase W) W.tempered l)
  have hu := (e.map.continuous.tendsto _).comp (a.strong_cuts W.tempered l)
  apply (C.op (Gaps.variation q o i)).graph.isClosed_topologicalClosure.mem_of_tendsto
    (ht.prodMk_nhds hu)
  exact Eventually.of_forall fun n => e.compact_link ha b p h c a (truncated_compact n l)

theorem channel (d : WordCore W) (a : Channel (kinBase W) (source (kinBase W) c o i))
    (v : T.domain) : Linked C (Gaps.variation q o i) (e.map v) (e.map (a.q v)) := by
  induction d v using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l,rfl⟩ := hy
    exact e.schwartz ha b p h c a l
  | zero =>
    rw [map_zero,Submodule.coe_zero,map_zero]
    exact (C.op _).graph.topologicalClosure.zero_mem
  | add _ _ _ _ hx hy =>
    rw [Submodule.coe_add,map_add,map_add,map_add]
    exact hx.plus hy
  | smul z _ _ hx =>
    rw [Submodule.coe_smul,map_smul,map_smul,map_smul]
    exact hx.scale z

end Placement
end ChargeLimit.Heat.Bridge
