import OriginalFields.Interior

/-! Exact centering preserves positivity on each closed finite alphabet. -/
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
open MassLift

theorem bounded_form (b : InteriorBound D i) (hd : 0 < δ)
    (closed : ∀ V ∈ D.G, D.θ μ V ∈ D.G) :
    BoundedForm D i μ δ (MassLift.readings D i) := by
  intro w v hw hv
  obtain ⟨a,s⟩ := joined_half hd hw hv
  exact b δ _ hd (doubled_labels (D := D) (i := i) (δ := δ) hw hv closed) a s

theorem centers_reflect (e : ∀ᶠ i in atTop, InteriorBound D i) (p : ReflectionPositive D) :
    ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → Reflects D i μ δ (centerDiff D i) := by
  filter_upwards [e,mean_reflection_of_positive p] with i hi hi' μ δ hd a ha
  refine ⟨hi δ _ hd ha.1 ha.2.1 ha.2.2.2,?_⟩
  exact hi' a.1 (ha.1 a (List.mem_singleton_self _)) μ δ a.2 hd ha.2.1
    (ha.2.2.1 a (List.mem_singleton_self _))

theorem recenter (e : ∀ᶠ i in atTop, InteriorBound D i)
    (l : ∀ μ, ∀ V ∈ D.G, D.θ μ V ∈ D.G) (p : ReflectionPositive D) :
    ReflectionPositive D.mean := by
  filter_upwards [p,e,centers_reflect e p] with i hi bi t μ δ hd
  have h : GoodForm D i μ δ (MassLift.readings D i) := hi μ δ hd
  have a := h.expansion (bounded_form bi hd (l μ)) (t μ δ hd)
  rw [← center_expanded] at a
  exact a

theorem centered_cones (p : ReflectionPositive D) (e : FiniteBounds D)
    (f : StripBound.Family D 𝓐) : ∀ᶠ i in atTop, FinitePeriod D i 𝓐 := by
  exact recenter (e 𝓐 f) f.close (restrict_positive p f)

theorem positive_tail (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (g : Conventions D) (p : ReflectionPositive D) (e : FiniteBounds D) :
    FiniteTail D :=
  finite_tail m g fun _ => centered_cones p e

#print axioms OriginalFields.bounded_form
#print axioms OriginalFields.centers_reflect
#print axioms OriginalFields.recenter
#print axioms OriginalFields.centered_cones
#print axioms OriginalFields.positive_tail

end OriginalFields
end
