import TargetWardExponential.Placement
import TargetWardExponential.Closed

/-! Termwise registration yields the exact Ward number on every subword, including cancellations and constants. The corrected relation is uniform in the exterior. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
open TargetContactJets TargetPlaneJets
open scoped ContDiff
variable {ι : Type*} {d : ι → ℕ}
variable {R : Type*} {G : Type*} [Group G] [Fintype G]
variable {system : R → Row d} {ρ : G →* Module.End ℝ (Data d)}
variable {K : Sheet d J} {u : Data d} {s L M S : Finset J}
variable {A B : J → Table J} {b c Z : Table J}
theorem expansion (L s : Finset J) (A : J → Table J) (F : Table J) :
    act p L A F s =
      ∑ ia ∈ L ×ˢ s.powerset, multiplier p A s ia * F (generation s ia) := by
  rw [act,Finset.sum_apply,sum_product]
  simp only [along,conv,mark,generation,multiplier,mul_assoc]

omit [Fintype G] in
theorem registered (w : Solution system ρ u) (h : Registered p K system L S A b) :
    Agree S (act p L A (numbers K u)) b := by
  intro s v
  obtain ⟨r,x,e,g,t⟩ := h s v
  rw [expansion,← g,← w.2.2 r x,value,← sum_attach]
  symm
  rw [← show ∑ j : ↥(L ×ˢ s.powerset),
       multiplier p A s j.val * numbers K u (generation s j.val) =
     ∑ j ∈ (L ×ˢ s.powerset).attach,
       multiplier p A s j.val * numbers K u (generation s j.val) from rfl]
  exact Fintype.sum_equiv e _ _ (fun j => placement (t j) u)

omit [Fintype G] in
theorem from_solution [Fintype J] (w : Solution system ρ u) (e : EvenTests p K)
    (a : Marked p L A) (q : Disjoint L S) (h : Registered p K system L S A b)
    (t : Ward p L S A b Z) :
    Agree S (act p L A (changeBy p (numbers K u) Z)) 0 :=
  cancel p a q (cluster_empty (no_small K w.1)) (even_tests p e u) t (registered p w h)

omit [Fintype G] in
theorem joint_direction [Fintype J] (f : Solution system ρ u) (e : EvenTests p K)
    (h : Disjoint L M) (q : Disjoint L S) (r : Disjoint M S)
    (a : Marked p L A) (g : Marked p M B)
    (i : Registered p K system L (M ∪ S) A b)
    (j : Registered p K system M (L ∪ S) B c)
    (v : Ward p L (M ∪ S) A b Z) (w : Ward p M (L ∪ S) B c Z) :
    Agree S (commutator p L A M B (changeBy p (numbers K u) Z)) 0 ∧
    Agree S (bracket p L A M B (changeBy p (numbers K u) Z)) 0 ∧
    Agree S (bracket p L A M B (numbers K u)) (act p L A c - act p M B b) :=
  corrected p h q r a g (cluster_empty (no_small K f.1)) (even_tests p e u)
    (registered p f i) (registered p f j) v w

end
end TargetWardExponential

#print axioms TargetWardExponential.expansion
#print axioms TargetWardExponential.registered
#print axioms TargetWardExponential.from_solution
#print axioms TargetWardExponential.joint_direction
