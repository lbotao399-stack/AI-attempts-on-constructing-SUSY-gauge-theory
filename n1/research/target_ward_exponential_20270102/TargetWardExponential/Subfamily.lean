import TargetWardExponential.Time
import TargetWardExponential.InverseMatrix
import TargetWardExponential.Registration

/-! Only words from the chosen reflection family are tested for support separation. External marked slots may remain available in the larger table. -/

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
variable {θ : J ↪ J}
open scoped ComplexOrder
def Within (θ : J ↪ J) (S : Finset J) (K : Sheet d J) :=
  ∀ s ⊆ S.map θ ∪ S, Crosses (S.map θ) s → ∀ a, K s = some a → OneSide a.test

def Conjugates (θ : J ↪ J) (S : Finset J) (K : Sheet d J)
    (ρ : G →* Module.End ℝ (Data d)) : Prop :=
  ∃ g, ∀ (v : Data d) s, s ⊆ S → numbers K (ρ g v) (s.map θ) = conj (numbers K v s)

theorem within_separate (w : Within θ S K) (u : Data d) :
    Separate (S.map θ) (restrictTo (S.map θ ∪ S) (numbers K u)) := by
  intro t c
  by_cases e : t ⊆ S.map θ ∪ S
  · rw [restrictTo,if_pos e]
    cases l : K t with
    | none => exact unused l u
    | some a =>
      rw [used l]
      exact wall_zero _ _ _ (w t e c a l) a.smooth
  simp [restrictTo,e]

omit [Fintype G] in
theorem within_conjugate (w : Conjugates θ S K ρ) (h : Solution system ρ u) :
    Reflected θ S (restrictTo (S.map θ ∪ S) (numbers K u)) := by
  obtain ⟨g,b⟩ := w
  intro t k
  have v := b u t k
  rw [h.2.1 g] at v
  rw [restrictTo,if_pos ((map_subset_map.mpr k).trans subset_union_left),
    restrictTo,if_pos (k.trans subset_union_right)]
  exact v

theorem kernel_restricted [Fintype J] (θ : J ↪ J) (S : Finset J)
    (F Z : Table J) :
    kernel θ S (changeBy p (restrictTo (S.map θ ∪ S) F) Z) =
    kernel θ S (changeBy p F Z) := by
  have g : Agree (S.map θ ∪ S) (expTable p (-restrictTo (S.map θ ∪ S) F))
      (expTable p (-F)) := by
    have b : -restrictTo (S.map θ ∪ S) F = restrictTo (S.map θ ∪ S) (-F) := by
      funext t
      by_cases l : t ⊆ S.map θ ∪ S <;> simp [restrictTo,l]
    rw [b,← restrict_exp]
    exact fun t l => by rw [restrictTo,if_pos l]
  ext a b
  have e : a.val.map θ ∪ b.val ⊆ S.map θ ∪ S :=
    union_subset_union (map_subset_map.mpr (mem_powerset.mp a.property))
      (mem_powerset.mp b.property)
  exact mul_agree p g (H:=Z) (K:=Z) (fun _ _ => rfl) _ e

omit [Fintype G] in
theorem reflected_words [Fintype J] (w : Solution system ρ u) (e : EvenTests p K)
    (m : Mirror p θ S) (t : Within θ S K) (c : Conjugates θ S K ρ) (Z : Table J) :
    ((kernel θ S (changeBy p (numbers K u) Z)).PosSemidef ↔ (kernel θ S Z).PosSemidef) ∧
    (kernel θ S (changeBy p (numbers K u) Z)).rank = (kernel θ S Z).rank := by
  have h := pure_part p (even_tests p e u) (S.map θ ∪ S)
  have z : restrictTo (S.map θ ∪ S) (numbers K u) ∅ = 0 := by
    simp [restrictTo,cluster_empty (no_small K w.1)]
  rw [← kernel_restricted p θ S]
  exact ⟨reflection_iff p m h z (within_separate t u) (within_conjugate c w) Z,
    kernel_rank p m h z (within_separate t u) (within_conjugate c w) Z⟩

end
end TargetWardExponential

#print axioms TargetWardExponential.Within
#print axioms TargetWardExponential.Conjugates
#print axioms TargetWardExponential.within_separate
#print axioms TargetWardExponential.within_conjugate
#print axioms TargetWardExponential.kernel_restricted
#print axioms TargetWardExponential.reflected_words
