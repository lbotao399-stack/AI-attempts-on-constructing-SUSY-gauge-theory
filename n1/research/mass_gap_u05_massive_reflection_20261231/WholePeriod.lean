import MassBridge.Generate

/-! Massive cutoff-limit positivity for every upper word. Only the original generating labels enter the signed estimate. -/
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
variable {u v q : Word} {A : Set Label} {x y' : Label} {s : ℂ} {φ : Test}

def matrixAt (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) :=
  fun x y => kernel D i μ N (W x) (W y)

def WholePeriod (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ Set.univ (W j)) → ∀ (c : Fin k → ℂ) (η : ℝ), 0 < η →
      ∀ᶠ N in atTop, CloseForm (matrixAt D i N μ W) c η

theorem all_fields (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (sp : Submodule.span ℂ D.G = ⊤) (a : MassivePeriod (actualNotes D) i) :
    WholePeriod D i := by
  intro μ δ hd k W hw c η hη
  have t : ∀ j, rowPair (kernel D i μ) (W j) ∈ rowSpace (kernel D i μ) (Strict tr i μ δ D.G) :=
    fun j => generate_rows h sp (W j) [] (by simp) (hw j)
  obtain ⟨l,U,b,u,e⟩ := reduce_family t c
  filter_upwards [a μ δ hd l U u b η hη] with N q
  change CloseForm (matrixAt D i N μ U) b η at q
  obtain ⟨r,hr,z⟩ := q
  refine ⟨r,hr,?_⟩
  have he : quadratic c (matrixAt D i N μ W) = quadratic b (matrixAt D i N μ U) := e N
  rw [he]
  exact z

theorem all_period (h : Floor tr i) (p : Covariant D.R)
    (l : ∀ μ V, D.θ μ V = lrefl (μ-1) V) (c : Conventions D)
    (a : FaceCondition (actualNotes D) i) : WholePeriod D i :=
  all_fields l c.span (actual_period h p l c a)

#print axioms MassBridge.matrixAt
#print axioms MassBridge.WholePeriod
#print axioms MassBridge.all_fields
#print axioms MassBridge.all_period

end MassBridge
end
