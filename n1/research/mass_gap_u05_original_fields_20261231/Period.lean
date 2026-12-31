import OriginalFields.Alphabets

/-! The period threshold may depend on a finite alphabet, independently of shifts and word length. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

def FinitePeriod (D : Notes tr) (i : ℕ) (A : Set Label) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ A (W j)) → ∀ (c : Fin k → ℂ) (η : ℝ), 0 < η →
      ∀ᶠ N in atTop, CloseForm (plainMatrix D i N μ W) c η

def FiniteTail (D : Notes tr) : Prop :=
  ∀ 𝓐 : Finset Label, ∀ᶠ i in atTop, FinitePeriod D i 𝓐

theorem extend_period (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    {A B : Set Label} (e : ∀ V ∈ A, V ∈ Submodule.span ℂ B)
    (a : FinitePeriod D i B) : FinitePeriod D i A := by
  intro μ δ hd k W hw c η hη
  have t : ∀ j, rowPair (plainKernel D i μ) (W j) ∈
      rowSpace (plainKernel D i μ) (Strict tr i μ δ B) :=
    fun j => span_rows h (W j) (fun p hp => e _ ((hw j).1 p hp)) [] (by simp)
      ⟨fun _ _ => Set.mem_univ _,(hw j).2⟩
  obtain ⟨l,U,b,u,r⟩ := reduce_family t c
  filter_upwards [a μ δ hd l U u b η hη] with N q
  obtain ⟨x,hx,z⟩ := q
  refine ⟨x,hx,?_⟩
  have he : quadratic c (plainMatrix D i N μ W) = quadratic b (plainMatrix D i N μ U) := r N
  rw [he]
  exact z

theorem finite_tail (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (g : Conventions D)
    (t : ∀ B, StripBound.Family D B → ∀ᶠ i in atTop, FinitePeriod D i B) :
    FiniteTail D := by
  intro A
  obtain ⟨B,e,a⟩ := finitely_generated g A
  filter_upwards [t B e] with i f
  exact extend_period h a f

#print axioms OriginalFields.FinitePeriod
#print axioms OriginalFields.FiniteTail
#print axioms OriginalFields.extend_period
#print axioms OriginalFields.finite_tail

end OriginalFields
end
