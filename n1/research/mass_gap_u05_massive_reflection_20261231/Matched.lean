import MassBridge.Comparison

/-! Multilinearity promotes comparison on the generating set to pointwise matching on all separated words. -/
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
variable {σ : Trajectory} {R' : Renormalization σ} {D₀ : Notes tr}

theorem match_all (s : Submodule.span ℂ G = ⊤)
    (h : ∀ V : Fin k → Label, (∀ j, V j ∈ G) → Matched R R' V f) :
    ∀ V, Matched R R' V f := by
  refine multi_ind _ G s h (fun V j => ?_) (fun V j x y hx hy => ?_) fun V j c x hx => ?_
  · have z (τ : Trajectory) (T : Renormalization τ) (i N : ℕ) :
        readings T i N k (update V j 0) f = 0 := by
      have e := corrAO_smul T i N V f j 0 0
      rw [zero_mul,smul_zero] at e
      exact e
    refine Eventually.of_forall fun i => ?_
    simp only [z,sub_zero]
    exact tendsto_const_nhds
  · filter_upwards [hx,hy] with i a b
    have e := a.add b
    rw [add_zero] at e
    apply e.congr
    intro N
    simp only [readings,BoundsSplit.word,corrAO_add]
    ring
  · filter_upwards [hx] with i a
    have e := a.const_mul c
    rw [mul_zero] at e
    apply e.congr
    intro N
    simp only [readings,BoundsSplit.word,corrAO_smul,mul_sub]

theorem compare_all (s : Submodule.span ℂ D₀.G = ⊤)
    (h : MassComparisonO R (meanO R) (exactNotes D₀)) :
    Near tr (corrAO R) (corrAO D₀.R) := by
  intro w hw
  have a : OffDiagonal (fun j => (w.get j).2) :=
    apart_iff.mpr ((Xi.sepA_tests w.get).mp (by rwa [List.ofFn_get]))
  have e := match_all (R:=R) (R':=D₀.R) (f:=fun j => (w.get j).2) s
    (fun V v => compare_generators h V v a) (fun j => (w.get j).1)
  have q : BoundsSplit.word (fun j => (w.get j).1) (fun j => (w.get j).2) = w := List.ofFn_get w
  simpa only [Matched,readings,q] using e

#print axioms MassBridge.match_all
#print axioms MassBridge.compare_all

end MassBridge
end
