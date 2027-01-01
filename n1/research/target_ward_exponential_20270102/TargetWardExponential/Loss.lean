import TargetWardExponential.Null
import TargetWardExponential.Sheet

/-! Two occurrences differ only by their level. The exact replacement on a test includes both the distinguished slot and its Koszul sign. -/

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
open MeasureTheory
variable {i j : J} {k : ℕ}

def raiseBy {n m : ℕ} (a : Column d n) (k : ℕ) (e : n = m) : Column d m :=
  ⟨a.label,a.arity.trans e,a.budget + 2*(k:ℤ),a.test,a.smooth,a.compact⟩

def Paired (K : Sheet d J) (i j : J) (k : ℕ) (S : Finset J) : Prop :=
  ∀ s ⊆ S, shuffle p {i} s = shuffle p {j} s ∧
   ((K (insert i s) = none ∧ K (insert j s) = none) ∨
    ∃ a e, K (insert j s) = some a ∧ K (insert i s) = some (raiseBy a k e))

def loss (K : Sheet d J) (u : Data d) (j : J) (k : ℕ) : Table J := fun s =>
  shuffle p {j} s *
  match K (insert j s) with
  | none => 0
  | some a => ∫ x, omitted u a.label a.budget k a.test x

theorem signed_band (g : Paired p K i j k S) (u : Data d) :
    Agree S (mark p j (numbers K u) - mark p i (numbers K u)) (loss p K u j k) := by
  intro s h
  obtain ⟨v,t⟩ := g s h
  rw [Pi.sub_apply,mark,mark,v,← mul_sub,loss]
  rcases t with ⟨r,l⟩ | ⟨a,e,r,l⟩
  · simp only [unused r,unused l,l,sub_self]
  rw [used r,used l,r]
  exact congrArg (shuffle p {j} s * ·) ((neg_sub _ _).symm.trans
    (signed_omission u a.label a.budget k a.smooth a.compact))

theorem lost_band [Fintype J] (q : i ∉ S) (r : j ∉ S)
    (g : Paired p K i j k S) (e : EvenTests p K) (z : NoSingleton u)
    (v : Agree S (mark p i Z) (mark p j Z)) :
    Agree S (mark p i (changeBy p (numbers K u) Z) - mark p j (changeBy p (numbers K u) Z))
      (conv p (loss p K u j k) (changeBy p (numbers K u) Z)) := by
  intro s h
  rw [null_change p q r (cluster_empty (no_small K z)) (even_tests p e u) v s h]
  exact mul_agree p (signed_band p g u) (fun _ _ => rfl) s h

end
end TargetWardExponential

#print axioms TargetWardExponential.raiseBy
#print axioms TargetWardExponential.Paired
#print axioms TargetWardExponential.loss
#print axioms TargetWardExponential.signed_band
#print axioms TargetWardExponential.lost_band
