import SectorFourth.Cumulant

/-! Taking successive limits of seven words and seven squares through the same four probes. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}

abbrev Data := (Fin 7 → ℂ) × (Fin 7 → ℝ)

def datum (T : Theory) (p : Marks T) : Data :=
  (readings T p, fun j => (vev T (square T (rows p j))).re)

def graph (c : Fin 7 → ℂ) : Data := (c,fun j => ‖c j‖ ^ 2)

def accessible (T : Theory) : Set Data :=
  closure {x | ∃ p, tests T p ∧ datum T p = x}

theorem access {p : Marks T} (h : tests T p) : datum T p ∈ accessible T :=
  subset_closure ⟨p,h,rfl⟩

theorem pass {v : ℕ → Data} {x : Data}
    (h : ∀ n, v n ∈ accessible T) (hl : Tendsto v atTop (𝓝 x)) :
    x ∈ accessible T :=
  isClosed_closure.mem_of_tendsto hl (Eventually.of_forall h)

theorem from_graph {c : Fin 7 → ℂ} (h : graph c ∈ accessible T) (hc : defect c ≠ 0) :
    ∃ p, Witness T p c := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose p hp he using hx
  have hu : Tendsto (fun n => datum T (p n)) atTop (𝓝 (graph c)) :=
    ht.congr fun n => (he n).symm
  have h₁ := (continuous_fst.tendsto _).comp hu
  have h₂ := (continuous_snd.tendsto _).comp hu
  exact ⟨p,hp,tendsto_pi_nhds.mp h₁,tendsto_pi_nhds.mp h₂,hc⟩

#print axioms SectorFourth.Data
#print axioms SectorFourth.datum
#print axioms SectorFourth.graph
#print axioms SectorFourth.accessible
#print axioms SectorFourth.access
#print axioms SectorFourth.pass
#print axioms SectorFourth.from_graph

end SectorFourth
end
