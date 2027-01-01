import ActualPrePointProfileRead432
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Actual continuum field-null quotient. The submodule is
defined from every physical distinct-point spectator slot, NOT
from the raw finite-period words or an arbitrary null space. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex
open scoped BigOperators
noncomputable section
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
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPointNull
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualNullSlotReplace
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuotientPoints

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuotientPointsMk
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuotientNullZero

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Filter Metric
open scoped Topology SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def actualSeparatedSmearedNull (W : Word V→ℂ) (a : V) : Prop :=
  ∀ k (i : Fin k) (w : Fin k→V) (η : Fin k→Test),
    Disjoined (List.ofFn fun j=>(Function.update w i a j,η j)) →
    W (List.ofFn fun j=>(Function.update w i a j,η j))=0

theorem actualDistinctProfileRadius {k : ℕ} (x : Fin k→Space)
    (hx : Function.Injective x) :
    ∃ r>0,∀ i j,i≠j → r+r<dist (x i) (x j) := by
  classical
  let pairs := (Finset.univ : Finset (Fin k×Fin k)).filter fun p=>p.1≠p.2
  let D := insert (1:ℝ) (pairs.image fun p=>dist (x p.1) (x p.2))
  have hD : D.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let d := D.min' hD
  have hd : 0<d := by
    dsimp only [d]
    rcases Finset.mem_insert.mp (D.min'_mem hD) with he|he
    · rw [he]; norm_num
    · obtain ⟨p,hp,hpd⟩ := Finset.mem_image.mp he
      rw [←hpd]
      exact dist_pos.mpr (fun he=>(Finset.mem_filter.mp hp).2 (hx he))
  refine ⟨d/4,by positivity,?_⟩
  intro i j hij
  have hm : dist (x i) (x j)∈D := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
  have hb := D.min'_le _ hm
  linarith

/-- The older separated-smeared null quotient and the actual
canonical point-null quotient are EXACTLY the same. This uses
the established actual integral read, not an extra null-rank
or a period-null hypothesis. -/
theorem actualSeparatedNullIffPointNull (W : Word V→ℂ) (G : Points V)
    (hread : ∀ k (w : Fin k→V) (η : Fin k→Test),
      Disjoined (List.ofFn fun i=>(w i,η i)) →
      W (List.ofFn fun i=>(w i,η i))=∫ y : Fin k→Space,(∏ i,η i (y i))*G k y w)
    (hpoint : ∀ k (x : Fin k→Space),Function.Injective x→
      ∀ w,IsPointValue W x w (G k x w)) (a : V) :
    actualSeparatedSmearedNull W a ↔ IsNull G a := by
  classical
  constructor
  · intro h k i w x hx
    have hzero : IsPointValue W x (Function.update w i a) 0 := by
      intro ε hε
      obtain ⟨r,hr,hsep⟩ := actualDistinctProfileRadius x hx
      refine ⟨r,hr,?_⟩
      intro η hη
      have hw := actualProfileWordDisjoined r x (Function.update w i a) η hη hsep
      rw [h k i w η hw,sub_self,norm_zero]
      exact hε.le
    exact actualIsPointValueUnique W x (Function.update w i a) _ _
      (hpoint k x hx _) hzero
  · intro h k i w η hw
    rw [hread k (Function.update w i a) η hw]
    have he : (fun y : Fin k→Space=>(∏ j,η j (y j))*G k y (Function.update w i a))=
        fun _=>0 := by
      funext y
      by_cases hy : Function.Injective y
      · rw [h k i w y hy,mul_zero]
      · unfold Function.Injective at hy
        push Not at hy
        obtain ⟨p,q,hpq,hne⟩ := hy
        have hd : Disjoint (tsupport (η p)) (tsupport (η q)) := by
          have hpair := List.pairwise_ofFn.mp hw.2
          rcases lt_or_gt_of_ne hne with hlt|hgt
          · exact hpair hlt
          · exact (hpair hgt).symm
        have hz : η p (y p)=0 ∨ η q (y q)=0 := by
          by_contra hn
          push Not at hn
          have hp : y p∈tsupport (η p) := subset_closure hn.1
          have hq : y q∈tsupport (η q) := subset_closure hn.2
          rw [←hpq] at hq
          exact Set.disjoint_left.mp hd hp hq
        have h0 : (∏ j,η j (y j))=0 := by
          rcases hz with hz|hz
          · exact Finset.prod_eq_zero (Finset.mem_univ p) hz
          · exact Finset.prod_eq_zero (Finset.mem_univ q) hz
        rw [h0,zero_mul]
    rw [he,integral_zero]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSeparatedNullIffPointNull
