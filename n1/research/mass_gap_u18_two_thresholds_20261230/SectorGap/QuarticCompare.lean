import SectorGap.QuarticUnits
import SectorGap.OddWalk

/-!
# Comparing the corrected field with the ordinary one

The constant in a comparison is uniform over link configurations.
This is essential for canceling it against the true one-point function.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder.Quartic

variable {n : ℕ}

def Compared (A B : Config n → Obs n) : Prop :=
  ∃ c : ℂ, ∀ U, order (B U) = A U - c • (1 : Obs n)

theorem Compared.add {A B F G : Config n → Obs n} (h : Compared A B) (k : Compared F G) :
    Compared (fun U => A U + F U) (fun U => B U + G U) := by
  obtain ⟨c,e⟩ := h
  obtain ⟨d,f⟩ := k
  exact ⟨c+d,fun U => by simp only [map_add,e,f,add_smul,sub_add_sub_comm]⟩

theorem Compared.smul {A B : Config n → Obs n} (h : Compared A B) (c : ℂ) :
    Compared (fun U => c • A U) (fun U => c • B U) := by
  obtain ⟨d,e⟩ := h
  exact ⟨c*d,fun U => by rw [map_smul,e,smul_sub,mul_smul]⟩

theorem compared_sum {ι : Type} (s : Finset ι) (A B : Config n → ι → Obs n)
    (h : ∀ i, Compared (fun U => A U i) (fun U => B U i)) :
    Compared (fun U => ∑ i ∈ s, A U i) (fun U => ∑ i ∈ s, B U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem short (z : ℂ) (l : List Factor) (h : l.length ≤ 3) :
    adjust z (average (LatticeGap.word l)) = average (LatticeGap.word l) := by
  rw [average_word,adjust_apply,map_smul,on_word]
  rcases classified l with ⟨v,rfl⟩|e
  · simp [letters] at h
  rw [e,smul_zero,smul_zero,add_zero]

theorem minimal {p : Factor} (h : p.1.weight ≤ 3) : ∃ i, p = factor i := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,i⟩),a⟩
  · simp only [Letter.weight] at h
    omega
  simp only [Letter.weight] at h
  have : ds = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨(i,a),by rw [this]; rfl⟩

theorem at_four {p q r s : Factor} (h : wordWeight [p,q,r,s] ≤ 12) :
    ∃ v, [p,q,r,s] = letters v := by
  have hp := minimum p
  have hq := minimum q
  have hr := minimum r
  have hs := minimum s
  simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  obtain ⟨i,rfl⟩ := minimal (p := p) (by omega)
  obtain ⟨j,rfl⟩ := minimal (p := q) (by omega)
  obtain ⟨k,rfl⟩ := minimal (p := r) (by omega)
  obtain ⟨l,rfl⟩ := minimal (p := s) (by omega)
  exact ⟨(i,j,k,l),rfl⟩

variable [NeZero n] (hn : 4 ≤ n) (x : Site n) {a : ℝ} (ha : 0 < a)

include hn in
theorem few (l : List Factor) (d : l.length ≤ 3) (h : wordWeight l ≤ 12) :
    Removed (fun U => polyAt a U x (average (LatticeGap.word l))) := by
  rcases l with _|⟨p,_|⟨q,_|⟨r,_|⟨s,l⟩⟩⟩⟩
  · exact projected (by omega) x a [] (by simp [wordWeight])
  · apply unchanged
    intro U
    rw [average_word]
    simp only [map_smul,LatticeGap.word,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,polyAt,FreeAlgebra.lift_ι_apply,fixed]
  · simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    simp only [average_word,map_smul]
    apply Removed.smul
    simp only [LatticeGap.word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,map_mul,polyAt,FreeAlgebra.lift_ι_apply,smul_mul_assoc,mul_smul_comm]
    exact ((third_order hn x p q (by omega)).smul _).smul _
  · exact triple (by omega) x a p q r h
  simp at d

include hn ha in
theorem projected_word (l : List Factor) (h : wordWeight l ≤ 12) :
    Compared (fun U => polyAt a U x (average (LatticeGap.word l)))
      (fun U => polyAt a U x (adjust (scale a) (average (LatticeGap.word l)))) := by
  by_cases d : l.length ≤ 3
  · simp only [short (scale a) l d]
    exact few hn x l d h
  have t := (length_cost l).trans h
  have m : l.length = 4 := by omega
  obtain ⟨p,q,r,s,rfl⟩ : ∃ p q r s, l = [p,q,r,s] := by
    rcases l with _|⟨p,_|⟨q,_|⟨r,_|⟨s,_|⟨t',l⟩⟩⟩⟩⟩ <;> simp at m
    exact ⟨_,_,_,_,rfl⟩
  obtain ⟨⟨i,j,k,l⟩,e⟩ := at_four h
  simp only [e,average_word,map_smul]
  exact Compared.smul ⟨_,fun U => physical x ha U i j k l⟩ _

include hn ha in
theorem local_field {P : Raw} (h : P ∈ polyDim 12) :
    Compared (fun U => polyAt a U x P) (fun U => polyAt a U x (adjust (scale a) P)) := by
  have t := h.1
  unfold rawDim at t
  suffices Compared (fun U => polyAt a U x (average P))
      (fun U => polyAt a U x (adjust (scale a) (average P))) by
    simpa only [invariant h] using this
  refine Submodule.span_induction
    (p := fun Q _ => Compared (fun U => polyAt a U x (average Q))
      (fun U => polyAt a U x (adjust (scale a) (average Q)))) ?_ ?_ ?_ ?_ t
  · rintro _ ⟨l,_,d,rfl⟩
    exact projected_word hn x ha l d
  · exact ⟨0,by simp⟩
  · intro A B _ _ f g
    simp only [map_add]
    exact f.add g
  · intro c A _ f
    simp only [map_smul]
    exact f.smul c

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.Compared.add
#print axioms SectorGap.LocalOrder.Quartic.Compared.smul
#print axioms SectorGap.LocalOrder.Quartic.compared_sum
#print axioms SectorGap.LocalOrder.Quartic.short
#print axioms SectorGap.LocalOrder.Quartic.minimal
#print axioms SectorGap.LocalOrder.Quartic.at_four
#print axioms SectorGap.LocalOrder.Quartic.few
#print axioms SectorGap.LocalOrder.Quartic.projected_word
#print axioms SectorGap.LocalOrder.Quartic.local_field
