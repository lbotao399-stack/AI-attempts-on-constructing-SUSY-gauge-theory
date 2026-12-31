import MassBridge.Generators

/-! A common cutoff subsequence for every region and every tuple of countably many labels on which the bound holds. -/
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

def ConvergesOn (X : ArrayOf Label) (c : ℕ → ℕ) (i : ℕ) (V : Fin k → Label)
    (b : CoverCode k) : Prop :=
  ∀ f, Fits (region b) f → Tendsto (fun N => X i (c N) k V f) atTop
    (𝓝 (XuGap.CommonOS.box X c i k V f))

theorem region_sub (h : Separate X) {V : Fin k → Label} {b : CoverCode k}
    (e : ConvergesOn X c i V b) :
    SubSlot (region b) (XuGap.CommonOS.box X c i k V) :=
  subslot_limit (X := fun N => X i (c N) k V) e
    (Eventually.of_forall fun N f _ j g _ => h.tests i (c N) k V f j g)

def ReadyAt (B : Set Label) (X : ArrayOf Label) (c : ℕ → ℕ) : Prop :=
  ∀ i k (V : Fin k → B) (b : CoverCode k),
    Control (region b) (fun N => X i N k (fun j => V j)) →
    ConvergesOn X c i (fun j => V j) b

theorem common_cutoffs (B : Set Label) [Countable B] (h : Separate X) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ReadyAt B X c := by
  let J := ℕ × Tuple B
  obtain ⟨c,hc,ht⟩ := patch_family (fun j : J => j.2.1)
    (fun j N => X j.1 N j.2.1 (fun i => j.2.2 i))
  refine ⟨c,hc,fun i k V p hb f hf => ?_⟩
  have e := ht (i,⟨k,V⟩) p hb (Eventually.of_forall fun N g _ j u _ =>
    h.tests i N k (fun l => V l) g j u) f hf
  exact e.limit

#print axioms MassBridge.ConvergesOn
#print axioms MassBridge.region_sub
#print axioms MassBridge.ReadyAt
#print axioms MassBridge.common_cutoffs

end MassBridge
end
