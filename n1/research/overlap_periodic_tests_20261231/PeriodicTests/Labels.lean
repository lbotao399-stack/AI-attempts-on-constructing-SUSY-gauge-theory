import PeriodicTests.Scalar

/-! It suffices to control the labels in a spanning set. No bound on the number of terms is needed. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open LatticeDag.Compact

variable {P : Programme} {X : Auxiliary P}

theorem span_labels {G : Set Label} (hg : Submodule.span ℂ G = ⊤)
    {k : ℕ} (f : Fin k → Test)
    (h : ∀ V : Fin k → Label, (∀ j, V j ∈ G) → Budget (fun i N => famP X i N k V f)) :
    ∀ V : Fin k → Label, Budget (fun i N => famP X i N k V f) := by
  refine multi_ind (fun V => Budget (fun i N => famP X i N k V f)) G hg h ?_ ?_ ?_
  · intro V a
    have e (i N : ℕ) : famP X i N k (update V a 0) f = 0 := by
      simpa only [zero_smul, zero_mul] using (multiP X).smulL i N k V f a 0 0
    simp only [e]
    exact budget_zero
  · intro V a x y hx hy
    simp only [(multiP X).addL]
    exact budget_add hx hy
  · intro V a c x hx
    simp only [(multiP X).smulL]
    exact budget_mul c hx

theorem pointwise_of_generators {G : Set Label} (hg : Submodule.span ℂ G = ⊤)
    (h : ∀ (k : ℕ) (V : Fin k → Label), (∀ j, V j ∈ G) → ∀ f : Fin k → Test, SepP X.d (List.ofFn f) →
      Budget (fun i N => famP X i N k V f)) : Pointwise X := by
  intro l hl
  let f : Fin l.length → Test := fun j => (l.get j).2
  let V : Fin l.length → Label := fun j => (l.get j).1
  have ht : tests l = List.ofFn f := by
    conv_lhs => rw [tests, ← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [ht] at hl
  have b := span_labels (X := X) hg f (fun W hw => h _ W hw f hl) V
  have hword : (List.ofFn fun j => (V j, f j)) = l := List.ofFn_get l
  simp only [famP, hword] at b
  exact b

end PeriodicTests

#print axioms PeriodicTests.span_labels
#print axioms PeriodicTests.pointwise_of_generators
