import StripBound.Kernels

/-! A common finite position for varying one label or one test in a word. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
open MeasureTheory Function
theorem locate (u v : Word) :
    ∃ (k : ℕ) (j : Fin k) (p : Fin k → Mark),
      ∀ q, List.ofFn (update p j q) = u ++ q :: v := by
  induction u with
  | nil =>
    refine ⟨v.length+1,0,Fin.cons (0,0) v.get,?_⟩
    intro q
    rw [List.ofFn_succ,update_self]
    simp only [Fin.succ_ne_zero,ne_eq,not_false_eq_true,update_of_ne,
      Fin.cons_succ,List.ofFn_get,List.nil_append]
  | cons p u ih =>
    obtain ⟨n,j,x,h⟩ := ih
    refine ⟨n+1,j.succ,Fin.cons p x,?_⟩
    intro q
    have e : (fun i : Fin n => update (Fin.cons p x : Fin (n+1) → Mark) j.succ q i.succ) =
        update x j q := by
      funext i
      by_cases h' : i = j
      · subst i; rw [update_self,update_self]
      rw [update_of_ne (mt Fin.succ_inj.mp h'),update_of_ne h',Fin.cons_succ]
    rw [List.ofFn_succ,e,h,update_of_ne (Ne.symm (Fin.succ_ne_zero j)),Fin.cons_zero]
    rfl

theorem slot (u v : Word) :
    ∃ (k : ℕ) (j : Fin k) (V : Fin k → Label) (F : Fin k → Test),
      ∀ W f, BoundsSplit.word (update V j W) (update F j f) = u ++ (W,f) :: v := by
  obtain ⟨k,j,p,h⟩ := locate u v
  refine ⟨k,j,fun i => (p i).1,fun i => (p i).2,?_⟩
  intro W f
  rw [← h,BoundsSplit.word]
  apply congrArg List.ofFn
  funext i
  by_cases e : i = j
  · subst i
    simp
  simp [update_of_ne e]

theorem order_iff {V : Fin k → Label} {F : Fin k → Test} :
    Ordered (BoundsSplit.word V F) ↔ TimeOrdered F := by
  rw [Ordered,BoundsSplit.word,List.pairwise_ofFn,TimeOrdered]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun j => a _ ((List.mem_ofFn' _ _).mpr ⟨j,rfl⟩),fun i j h => b h⟩
  · rintro ⟨a,b⟩
    refine ⟨?_,fun {_ _} h => b _ _ h⟩
    intro p hp
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact a i

theorem relabel (h : Ordered (u ++ (V,f) :: v)) (W : Label) :
    Ordered (u ++ (W,f) :: v) := by
  obtain ⟨k,j,L,F,e⟩ := slot u v
  rwa [← e,order_iff] at h ⊢

#print axioms StripBound.locate
#print axioms StripBound.slot
#print axioms StripBound.order_iff
#print axioms StripBound.relabel

end StripBound
end
