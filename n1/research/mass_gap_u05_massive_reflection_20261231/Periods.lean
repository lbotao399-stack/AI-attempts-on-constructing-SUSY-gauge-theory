import MassBridge.TwoScales

/-! A common pair of strictly increasing subsequences for the full separated domain. Multilinearity extends convergence from the spanning family after both selections. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}

def AllApart (X : ArrayOf Label) (p c : ℕ → ℕ) : Prop :=
  ∀ k V f, OffDiagonal f → Iterates (fun i N => X (p i) (c N) k V f)

theorem common_periods {B : Set Label} [Countable B] (h : Separate X)
    (hb : Submodule.span ℂ B = ⊤) (hc : StrictMono c) (t : ReadyAt B X c)
    (u : ∀ k (V : Fin k → B), TwoScales X (fun j => V j)) :
    ∃ p, StrictMono p ∧ AllApart X p c := by
  obtain ⟨p,hp,hs⟩ := patch_family (fun j : Tuple B => j.1)
    (fun j i => XuGap.CommonOS.box X c i j.1 (fun r => j.2 r))
  refine ⟨p,hp,fun k V f hf => ?_⟩
  obtain ⟨ρ,ε,he,hf⟩ := hf
  obtain ⟨w,hw,e⟩ := covered_apart hf he
  refine by_labels (h.both p c k f) iterates_stable hb (fun W => ?_) V
  obtain ⟨ht₁,ht₂⟩ := region_bound (V:=W) hc t (u k W) (half_pos he) e
  refine ⟨fun i => XuGap.CommonOS.box X c (p i) k (fun j => W j) f,?_,?_⟩
  · filter_upwards [hp.tendsto_atTop.eventually ht₁] with i hi
    exact hi f hw
  · exact hs ⟨k,W⟩ w ht₂ (ht₁.mono fun _ a => region_sub h a) f hw

theorem off_diagonal_compactness (h : Separate X) (sp : Submodule.span ℂ G = ⊤)
    (u : ∀ k (V : Fin k → Label), (∀ j, V j ∈ G) → TwoScales X V) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart X p c := by
  obtain ⟨B,hB,b,a⟩ := extract_generators sp
  letI := b.to_subtype
  obtain ⟨c,hc,t⟩ := common_cutoffs B h
  obtain ⟨p,hp,j⟩ := common_periods h a hc t fun k V => u k _ fun j => hB (V j).property
  exact ⟨p,c,hp,hc,j⟩

#print axioms MassBridge.AllApart
#print axioms MassBridge.common_periods
#print axioms MassBridge.off_diagonal_compactness

end MassBridge
end
