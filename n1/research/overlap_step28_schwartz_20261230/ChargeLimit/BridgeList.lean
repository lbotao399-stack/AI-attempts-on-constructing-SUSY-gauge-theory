import ChargeLimit.BridgeCodes
import ChargeLimit.BridgeProbes
import ChargeLimit.BridgeEmbedding

/-! Use only the countable compact alphabet and one fixed
positive separation. The current radius is computed from
the common support ball of the letters. -/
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

variable {B : TestFamily} {r : ℕ → D}

def ListTest (S : ℝ → Three → D → D) (C : Carrier G) (V : Evolution C S)
    (A : Rows V.flow) (Ω : UnitEnd V.flow) (q : Flux.Action D) (z y : ℂ)
    (B : TestFamily) (r : ℕ → D) : Prop :=
  ∀ o i n, ∀ a : Sample B n, Probe S C V A Ω (Gaps.variation q (!o) i)
    (ket (readWord B n a)) (response z y o i n (readWord B n a)) 1 r

namespace Placement
variable (e : Placement W V A Ω) (c : conserved T z y)
include e c

lemma closed_insertion (q : Flux.Action D) (o : Bool) (i : Fin 2) (n : ℕ)
    (a b : Word) (d : Paper.Field) :
    IsClosed {f : Test | Linked C (Gaps.variation q o i)
      (A.prepare Ω (ket (a ++ (d,f)::b))) (A.prepare Ω (response z y o i n (a ++ (d,f)::b)))} := by
  let K := kinBase W
  let s := sign (Physical.grade (a ++ (d,0)::b))
  obtain ⟨L,hL⟩ := source_adj K c o i (innerIndex n)
  have hc := e.map.continuous.comp ((word_path W a b d (vacuum K)).continuous)
  have hd := e.map.continuous.comp (((word_path W a b d).action hL s (vacuum K)).continuous)
  convert (C.op (Gaps.variation q o i)).graph.isClosed_topologicalClosure.preimage
    (hc.prodMk hd) using 1
  ext f
  simp only [mem_setOf_eq,← e.realize,evaluation_ket,response_eval _ c,
    grade_insertion a b d f]
  rfl

variable (ha : Reflected A) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
include ha b p

theorem lift_list (hr : Total G r) (h : ListTest S C V A Ω q z y B r) :
    SingleFlux S C V A Ω q z y := by
  intro o i l hl
  obtain ⟨n,hn⟩ := cover hl
  refine ⟨n,hn,1,one_pos,?_⟩
  let a := Gaps.Expression.charge (q := q) o i
  rw [compare_iff b p ha a one_pos]
  apply extend_ball B n (fun u => Linked C (Gaps.variation q o i) (A.prepare Ω (ket u))
    (A.prepare Ω (response z y o i n u))) (e.closed_insertion c q o i n) _ hn
  intro x
  apply (compare_iff b p ha a one_pos _ _).mp
  exact (probe_iff b p ha a hr one_pos _ _).mp (h o i n x)

omit ha b p in
lemma one_radius (o : Bool) (i : Fin 2) (hn : Covers n l) {m : ℕ} (hm : Covers m l) :
    A.prepare Ω (response z y o i n l) = A.prepare Ω (response z y o i m l) := by
  obtain ⟨k,hk,ht⟩ := ((stable (kinBase W) (source (kinBase W) c o i) hn).and
    (stable (kinBase W) (source (kinBase W) c o i) hm)).exists
  rw [← e.realize,← e.realize,response_eval _ c,response_eval _ c,hk,ht]

theorem list_of_single (h : SingleFlux S C V A Ω q z y) (B : TestFamily) (r : ℕ → D) :
    ListTest S C V A Ω q z y B r := by
  intro o i n x
  have hn := sample_cover B n x
  have hl : CompactWord (readWord B n x) := fun j hj => supported.compact (hn j hj)
  obtain ⟨m,hm,hg⟩ := h.graph b p ha o i hl
  rw [e.one_radius c o i hm hn] at hg
  have hd := (compare_iff b p ha (Gaps.Expression.charge o i) one_pos _ _).mpr hg
  exact fun k => hd (r k)

end Placement
end ChargeLimit.Heat.Bridge
