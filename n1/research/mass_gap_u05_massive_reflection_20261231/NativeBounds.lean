import MassBridge.Native

/-! A bound at both scales for any separated tuple of generators. Exact centering makes expansion over sublists unnecessary. -/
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

theorem Native.bounds (a : Native D) (V : Fin k → Label) (hV : ∀ j, V j ∈ D.G) :
    TwoScales (readings (restore D)) V := by
  classical
  intro ρ ε hε
  choose 𝓦 h1 h2 h3 using fun j => a.conventions.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  obtain ⟨K, r, hK, h⟩ := a.words 𝓥
    (fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj)
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) k ρ ε hε
  refine ⟨K,norms r,hK,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp,C,hC,hu⟩ := hi
  constructor
  · intro f hf η hη
    obtain ⟨δ,hδ,hle⟩ := prod_eps (fun j => (norms r).sup
      (schwartzSeminormFamily ℂ E4 ℂ) (f j)) K hη
    obtain ⟨g,hg,hg1,hc⟩ := normalize_apart (tr:=tr) r hf hδ
    have hw := apart_unit hV𝓥 hg hg1
    filter_upwards [hp _ hw] with N hN
    rw [hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hN
      (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)
  · refine ⟨C,hC,?_⟩
    filter_upwards [hu] with N hN f hf
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ,hδ,hle⟩ := prod_eps (fun j => (norms r).sup
      (schwartzSeminormFamily ℂ E4 ℂ) (f j)) C hη
    obtain ⟨g,hg,hg1,hc⟩ := normalize_apart (tr:=tr) r hf hδ
    have hw := apart_unit hV𝓥 hg hg1
    rw [hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hN _ hw)
      (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)

theorem Native.converges (a : Native D) :
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c :=
  off_diagonal_compactness (readings_separate _) a.conventions.span fun _ => a.bounds

#print axioms MassBridge.Native.bounds
#print axioms MassBridge.Native.converges

end MassBridge
end
