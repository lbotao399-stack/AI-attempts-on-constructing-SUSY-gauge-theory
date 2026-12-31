import SectorGap.ContactShift

/-!
# Configuration-independent subtractions for low-weight pairs

A contraction of two undifferentiated gluinos gives a constant.
If exactly one covariant derivative occurs, both shifts miss the
other gluino's site. A curvature factor is a scalar at fixed links.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder
variable {n : ℕ}

/-- A single scalar works on the whole link space. -/
def Removed (A : Config n → Obs n) : Prop :=
  ∃ c : ℂ, ∀ U, order (A U) = A U - c • (1 : Obs n)

theorem unchanged {A : Config n → Obs n} (h : ∀ U, order (A U) = A U) :
    Removed A :=
  ⟨0,fun U => by rw [zero_smul,sub_zero,h]⟩

theorem Removed.add {A B : Config n → Obs n} (a : Removed A) (b : Removed B) :
    Removed (fun U => A U + B U) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c + d,fun U => by simp only [map_add,h,k,add_smul,sub_add_sub_comm]⟩

theorem Removed.smul {A : Config n → Obs n} (a : Removed A) (z : ℂ) :
    Removed (fun U => z • A U) := by
  obtain ⟨c,h⟩ := a
  exact ⟨z * c,fun U => by rw [map_smul,h,smul_sub,mul_smul]⟩

theorem removed_sum {ι : Type} (s : Finset ι) (A : Config n → ι → Obs n)
    (h : ∀ i, Removed fun U => A U i) :
    Removed (fun U => ∑ i ∈ s, A U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact unchanged (fun U => by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [NeZero n]

theorem gluinos (hn : 2 ≤ n) (x : Site n) (i j : Fin 4) (a b : Fin 3)
    (ds es : List (Fin 4)) (h : ds.length + es.length ≤ 1) :
    Removed (fun U => factorAt U x (.gluino ds i,a) * factorAt U x (.gluino es j,b)) := by
  simp only [factorAt]
  rcases ds with _ | ⟨μ,_|⟨ν,l⟩⟩ <;> rcases es with _ | ⟨σ,_|⟨τ,k⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at h <;> try omega
  · exact ⟨contact (x,i,a) (x,j,b),fun U => by simp only [bare,pair]⟩
  · apply unchanged
    intro U
    rw [bare]
    exact right_row _ _ (derivative hn U σ (x,j,b))
  · apply unchanged
    intro U
    rw [bare]
    exact left_row _ _ (derivative hn U μ (x,i,a))

theorem pair_cases (x : Site n) (p q : Factor) :
    Removed (fun U => factorAt U x p * factorAt U x q) ∨
      ∃ ds es i j a b, p = (.gluino ds i,a) ∧ q = (.gluino es j,b) := by
  rcases p with ⟨(⟨ds,μ,ν⟩ | ⟨ds,i⟩),a⟩
  · left
    apply unchanged
    intro U
    rcases q with ⟨(_ | _),b⟩ <;>
      simp only [factorAt,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        one_row,empty]
  rcases q with ⟨(⟨es,μ,ν⟩ | ⟨es,j⟩),b⟩
  · left
    apply unchanged
    intro U
    simp only [factorAt,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_smul,one_row]
  exact Or.inr ⟨ds,es,i,j,a,b,rfl,rfl⟩

theorem factors (hn : 2 ≤ n) (x : Site n) (p q : Factor)
    (h : p.1.weight + q.1.weight ≤ 8) :
    Removed (fun U => factorAt U x p * factorAt U x q) := by
  rcases pair_cases x p q with z|⟨ds,es,i,j,a,b,rfl,rfl⟩
  · exact z
  apply gluinos hn x i j a b ds es
  simp only [Letter.weight] at h
  omega

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.unchanged
#print axioms SectorGap.LocalOrder.Removed.add
#print axioms SectorGap.LocalOrder.Removed.smul
#print axioms SectorGap.LocalOrder.removed_sum
#print axioms SectorGap.LocalOrder.gluinos
#print axioms SectorGap.LocalOrder.pair_cases
#print axioms SectorGap.LocalOrder.factors
