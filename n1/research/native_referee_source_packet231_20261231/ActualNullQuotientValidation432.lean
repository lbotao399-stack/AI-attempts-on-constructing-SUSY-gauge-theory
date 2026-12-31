import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Exact semantic extraction of actual point-null finite
quotient construction only, with literal Paper.Space and
#2330 Points/IsNull definitions; no Schwartz or physical
dependency chain. Proof bodies are copied unchanged.
Not full strict #2330 native integration. -/
namespace ActualNullQuotientValidation
open Complex
open scoped BigOperators
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Points (V : Type) [AddCommGroup V] [Module ℂ V] := ∀ k : ℕ, (Fin k → Space) → MultilinearMap ℂ (fun _ : Fin k => V) ℂ
def IsNull {V : Type} [AddCommGroup V] [Module ℂ V] (G : Points V) (v : V) : Prop :=
  ∀ k (i : Fin k) (w : Fin k → V) y, Function.Injective y → G k y (Function.update w i v) = 0

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualNullZero (G : Points V) : IsNull G 0 := by
  intro k i w y hy
  exact (G k y).map_update_zero w i

def actualPointNull (G : Points V) : Submodule ℂ V where
  carrier := {v | IsNull G v}
  zero_mem' := actualNullZero G
  add_mem' := by
    intro a b ha hb k i w y hy
    rw [(G k y).map_update_add,ha _ _ _ _ hy,hb _ _ _ _ hy,zero_add]
  smul_mem' := by
    intro c a ha k i w y hy
    rw [(G k y).map_update_smul,ha _ _ _ _ hy,smul_zero]

theorem actualNullSlotReplace (G : Points V) {k : ℕ}
    (y : Fin k→Space) (hy : Function.Injective y) (w : Fin k→V) (i : Fin k)
    (a b : V) (h : a-b∈actualPointNull G) :
    G k y (Function.update w i a)=G k y (Function.update w i b) := by
  have hn : IsNull G (a-b) := h
  have h0 := hn k i w y hy
  rw [(G k y).map_update_sub] at h0
  exact sub_eq_zero.mp h0

abbrev ActualPointQuotient (G : Points V) := V ⧸ actualPointNull G

def actualPointRepr (G : Points V) (v : ActualPointQuotient G) : V :=
  Classical.choose ((Submodule.Quotient.mk_surjective (actualPointNull G)) v)

theorem actualPointReprMk (G : Points V) (v : ActualPointQuotient G) :
    (Submodule.Quotient.mk (actualPointRepr G v):ActualPointQuotient G)=v :=
  Classical.choose_spec ((Submodule.Quotient.mk_surjective (actualPointNull G)) v)

theorem actualPointReprAddNull (G : Points V) (a b : ActualPointQuotient G) :
    actualPointRepr G (a+b)-(actualPointRepr G a+actualPointRepr G b)∈actualPointNull G := by
  apply (Submodule.Quotient.eq (actualPointNull G)).mp
  rw [Submodule.Quotient.mk_add,actualPointReprMk,actualPointReprMk,actualPointReprMk]

theorem actualPointReprSMulNull (G : Points V) (c : ℂ) (a : ActualPointQuotient G) :
    actualPointRepr G (c • a)-c • actualPointRepr G a∈actualPointNull G := by
  apply (Submodule.Quotient.eq (actualPointNull G)).mp
  rw [Submodule.Quotient.mk_smul,actualPointReprMk,actualPointReprMk]

/-- Canonical actual quotient point kernel, with zero on unused
diagonal. Multilinearity follows from one null-slot shift in the
TRUE selected G, without identifying any finite-period vectors. -/
def actualQuotientPoints (G : Points V) : Points (ActualPointQuotient G) := fun k y=>by
  classical
  by_cases hy : Function.Injective y
  · exact
      { toFun:=fun w=>G k y (fun i=>actualPointRepr G (w i))
        map_update_add' := by
          let d : DecidableEq (Fin k) := inferInstance
          intro inst w i a b
          cases Subsingleton.elim d inst
          have hcomp (c : ActualPointQuotient G) :
              (fun j=>actualPointRepr G ((Function.update w i c) j))=
                Function.update (fun j=>actualPointRepr G (w j)) i (actualPointRepr G c) := by
            funext j
            by_cases h:j=i <;> simp [Function.update,h]
          rw [hcomp,hcomp,hcomp]
          rw [actualNullSlotReplace G y hy (fun j=>actualPointRepr G (w j)) i
              (actualPointRepr G (a+b)) (actualPointRepr G a+actualPointRepr G b)
              (actualPointReprAddNull G a b),
            (G k y).map_update_add]
        map_update_smul' := by
          let d : DecidableEq (Fin k) := inferInstance
          intro inst w i c a
          cases Subsingleton.elim d inst
          have hcomp (b : ActualPointQuotient G) :
              (fun j=>actualPointRepr G ((Function.update w i b) j))=
                Function.update (fun j=>actualPointRepr G (w j)) i (actualPointRepr G b) := by
            funext j
            by_cases h:j=i <;> simp [Function.update,h]
          rw [hcomp,hcomp]
          rw [actualNullSlotReplace G y hy (fun j=>actualPointRepr G (w j)) i
              (actualPointRepr G (c • a)) (c • actualPointRepr G a)
              (actualPointReprSMulNull G c a),
            (G k y).map_update_smul] }
  · exact 0

theorem actualQuotientPointsRead (G : Points V) {k : ℕ} (y : Fin k→Space)
    (hy : Function.Injective y) (w : Fin k→ActualPointQuotient G) :
    actualQuotientPoints G k y w=G k y (fun i=>actualPointRepr G (w i)) := by
  simp [actualQuotientPoints,hy]

/-- The same physical point read is unchanged by finitely many
null replacements, preserving the order and all other slots. -/
theorem actualAllNullSlotsReplace (G : Points V) {k : ℕ} (y : Fin k→Space)
    (hy : Function.Injective y) (a b : Fin k→V)
    (hn : ∀ i,a i-b i∈actualPointNull G) : G k y a=G k y b := by
  classical
  let mixed (s : Finset (Fin k)) (i : Fin k) := if i∈s then a i else b i
  have h (s : Finset (Fin k)) : G k y (mixed s)=G k y b := by
    induction s using Finset.induction_on with
    | empty=>simp [mixed]
    | @insert i s hnot ih=>
      have hnew : mixed (insert i s)=Function.update (mixed s) i (a i) := by
        funext j
        by_cases he:j=i
        · subst j; simp [mixed]
        · simp [mixed,Finset.mem_insert,he]
      have hold : Function.update (mixed s) i (b i)=mixed s := by
        funext j
        by_cases he:j=i
        · subst j; simp [mixed,hnot]
        · simp [Function.update,he]
      rw [hnew,actualNullSlotReplace G y hy _ i _ _ (hn i),hold,ih]
  simpa [mixed] using h Finset.univ

theorem actualQuotientPointsMk (G : Points V) {k : ℕ} (y : Fin k→Space)
    (hy : Function.Injective y) (w : Fin k→V) :
    actualQuotientPoints G k y (fun i=>Submodule.Quotient.mk (w i))=G k y w := by
  rw [actualQuotientPointsRead G y hy]
  apply actualAllNullSlotsReplace G y hy
  intro i
  exact (Submodule.Quotient.eq (actualPointNull G)).mp (actualPointReprMk G _)

/-- The actual continuum field quotient has NO additional point
null labels. This follows from arbitrary physical spectators,
not a finite-dimensional rank guess or a period-null premise. -/
theorem actualQuotientNullZero (G : Points V) (v : ActualPointQuotient G)
    (h : IsNull (actualQuotientPoints G) v) : v=0 := by
  obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_surjective (actualPointNull G)) v
  apply (Submodule.Quotient.mk_eq_zero (actualPointNull G)).mpr
  intro k i w y hy
  have he : (fun j=> (Submodule.Quotient.mk ((Function.update w i a) j):ActualPointQuotient G))=
      Function.update (fun j=>Submodule.Quotient.mk (w j)) i (Submodule.Quotient.mk a) := by
    funext j
    by_cases h:j=i <;> simp [Function.update,h]
  rw [←actualQuotientPointsMk G y hy (Function.update w i a),he]
  exact h k i _ y hy


end
end ActualNullQuotientValidation
#print axioms ActualNullQuotientValidation.actualPointNull
#print axioms ActualNullQuotientValidation.actualNullSlotReplace
#print axioms ActualNullQuotientValidation.actualQuotientPoints

#print axioms ActualNullQuotientValidation.actualQuotientPointsMk
#print axioms ActualNullQuotientValidation.actualQuotientNullZero
