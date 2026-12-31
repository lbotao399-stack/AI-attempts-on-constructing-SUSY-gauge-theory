import ChargeLimit.EquationSegment

/-! The four active edges of a fine square are different, even at coarse period
one. Only six active squares can be hit by a single fine direction. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

abbrev Face (N : ℕ+) := Paper.Lattice (N*2) × Fin 4 × Fin 4

def visits (p : Face N) (e : Edge (N*2)) : Prop :=
  (p.1,p.2.1) = e ∨ (p.1+unitStep p.2.1,p.2.2) = e ∨
    (p.1,p.2.2) = e ∨ (p.1+unitStep p.2.2,p.2.1) = e

instance (p : Face N) (e : Edge (N*2)) : Decidable (visits p e) := by
  unfold visits; infer_instance

def incident (e : Edge (N*2)) : Finset (Face N) :=
  Finset.univ.filter fun p => p.2.1 < p.2.2 ∧ visits p e

abbrev Index (e : Edge (N*2)) := {j : Fin 4 // j ≠ e.2} × Bool

def square (e : Edge (N*2)) (q : Index e) : Face N :=
  (if q.2 then e.1 - unitStep q.1.val else e.1,
    min e.2 q.1.val,max e.2 q.1.val)

lemma back (z : Paper.Lattice (N*2)) (i : Fin 4) : z - unitStep i ≠ z := by
  intro h
  have hz := sub_eq_self.mp h
  exact site_odd (0:Paper.Lattice N) 0 i (by rw [hz,add_zero])

lemma jump (z : Paper.Lattice (N*2)) (i : Fin 4) : z + unitStep i ≠ z := by
  intro h
  exact back z i (by rw [sub_eq_iff_eq_add]; exact h.symm)

theorem injective (e : Edge (N*2)) : Function.Injective (square e) := by
  rintro ⟨⟨i,hi⟩,s⟩ ⟨⟨j,hj⟩,t⟩ h
  simp only [square,Prod.mk.injEq] at h
  obtain ⟨h,a,b⟩ := h
  have k : i = j := by
    have l := congrArg₂ (fun x y : Fin 4 => x.val + y.val) a b
    have k (p q : Fin 4) : (min p q).val + (max p q).val = p.val + q.val := by
      rcases le_total p q with u|u
      · rw [min_eq_left u,max_eq_right u]
      rw [min_eq_right u,max_eq_left u,Nat.add_comm]
    simp only [k] at l
    omega
  subst j
  cases s <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · rfl
  · exact (back e.1 i h.symm).elim
  · exact (back e.1 i h).elim
  rfl

lemma six (e : Edge (N*2)) : Fintype.card (Index e) = 6 := by
  have h (i : Fin 4) : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
    fin_cases i <;> decide
  unfold Index
  rw [Fintype.card_prod,h,Fintype.card_bool]

end ChargeLimit.Force
