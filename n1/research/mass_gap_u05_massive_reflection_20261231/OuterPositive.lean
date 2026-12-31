import MassBridge.TwoPass

/-! All four reflected kernels on the selected separated domain are positive semidefinite, including every upper family with overlapping time projections. -/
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label} {A : Fin k → Fin k → ℂ}

theorem AllApart.word (h : AllApart (readings (restore D)) p c) (a : Xi.SepA (Xi.tests w)) :
    (∀ᶠ i in atTop, Tendsto (fun N => corrAO (restore D) (p i) (c N) w) atTop
      (𝓝 (FieldNodes.val (boxRead (readings (restore D)) p c i) w))) ∧
    Tendsto (fun i => FieldNodes.val (boxRead (readings (restore D)) p c i) w) atTop
      (𝓝 (FieldNodes.val (outer (readings (restore D)) p c) w)) := by
  have e : BoundsSplit.word (fun j => (w.get j).1) (fun j => (w.get j).2) = w :=
    List.ofFn_get w
  have t := h.limits (fun j => (w.get j).1)
    (apart_of_word (f := fun j => (w.get j).2) (fun j => (w.get j).1) (by rwa [e]))
  simp only [readings,e] at t
  exact t

theorem AllApart.paired (h : AllApart (readings (restore D)) p c)
    (a : ∀ j, Upper μ (W j)) :
    PairedLimit D p c (boxRead (readings (restore D)) p c) (outer (readings (restore D)) p c) μ W :=
  fun x y => h.word (upper_doubled D (a x) (a y))

open scoped ComplexOrder

def Reflection (D : Notes tr) (S : Schwinger) : Prop :=
  ∀ (μ : Fin 4) (k : ℕ) (W : Fin k → Word), (∀ j, Upper μ (W j)) →
    (show Matrix (Fin k) (Fin k) ℂ from schwingerMatrix D S μ W).PosSemidef

theorem AllApart.positive (h : AllApart (readings (restore D)) p c)
    (hp : StrictMono p) (hc : StrictMono c) (e : ∀ᶠ i in atTop, WholePeriod D i) :
    Reflection D (outer (readings (restore D)) p c) :=
  fun _ _ _ a => (gram_iff _).mp
    (cone_limit hp hc (h.paired a) (eventually_cone e a))

#print axioms MassBridge.AllApart.word
#print axioms MassBridge.AllApart.paired
#print axioms MassBridge.Reflection
#print axioms MassBridge.AllApart.positive

end MassBridge
end
