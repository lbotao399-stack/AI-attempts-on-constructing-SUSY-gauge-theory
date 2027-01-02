import ActualOldNativeFixedCountableShape432
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432 MeasureTheory Matrix
open scoped BigOperators
noncomputable section
variable {Z I J K Read:Type}[MeasurableSpace Z]
def ActualOldNativeFixedCoeffMeasurable432 (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
    (h:∀z,ActualOldNativeFixedCountableShape432 A (B z)):Prop:=
  ∀i j p a b,Measurable (fun z=>(B z).coeff i j ((h z).shape i j p) a b)
theorem actualOldNativeFixedCoeffConstMeasurable432(A:ActualCountableColorPath I J Read):
    ActualOldNativeFixedCoeffMeasurable432 (Z:=Z) A (fun _=>A) (fun _=>refl A):=
  fun _ _ _ _ _=>measurable_const
theorem actualOldNativeFixedCoeffMulMeasurable432
    {A:ActualCountableColorPath I J Read}{B:Z→ActualCountableColorPath I J Read}
    {C:ActualCountableColorPath J K Read}{D:Z→ActualCountableColorPath J K Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))(hC:∀z,ActualOldNativeFixedCountableShape432 C (D z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA)(hCm:ActualOldNativeFixedCoeffMeasurable432 C D hC):
    ActualOldNativeFixedCoeffMeasurable432 (A.mul C) (fun z=>(B z).mul (D z)) (fun z=>(hA z).mul (hC z)):=by
  intro i k p a b
  change Measurable (fun z=>((B z).coeff i p.1 ((hA z).shape i p.1 p.2.1)*
    (D z).coeff p.1 k ((hC z).shape p.1 k p.2.2)) a b)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ (fun c _=>(hAm i p.1 p.2.1 a c).mul (hCm p.1 k p.2.2 c b))
theorem actualOldNativeFixedCoeffAddMeasurable432
    {A C:ActualCountableColorPath I J Read}{B D:Z→ActualCountableColorPath I J Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))(hC:∀z,ActualOldNativeFixedCountableShape432 C (D z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA)(hCm:ActualOldNativeFixedCoeffMeasurable432 C D hC):
    ActualOldNativeFixedCoeffMeasurable432 (A.add C) (fun z=>(B z).add (D z)) (fun z=>(hA z).add (hC z)):=by
  intro i j p a b
  cases p with
  | inl p=>exact hAm i j p a b
  | inr p=>exact hCm i j p a b
theorem actualOldNativeFixedCoeffScaleMeasurable432
    {A:ActualCountableColorPath I J Read}{B:Z→ActualCountableColorPath I J Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA)(v w:ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (A.scale v) (fun z=>(B z).scale w) (fun z=>(hA z).scale v w):=by
  intro i j p a b
  change Measurable (fun z=>(w • (B z).coeff i j ((hA z).shape i j p)) a b)
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact measurable_const.mul (hAm i j p a b)
theorem actualOldNativeFixedCoeffAdjMeasurable432
    {A:ActualCountableColorPath I J Read}{B:Z→ActualCountableColorPath I J Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA):
    ActualOldNativeFixedCoeffMeasurable432 A.adj (fun z=>(B z).adj) (fun z=>(hA z).adj):=by
  intro j i p a b
  exact (continuous_star : Continuous (star:ℂ→ℂ)).measurable.comp (hAm i j p b a)
theorem actualOldNativeFixedCoeffPowMeasurable432 [DecidableEq I]
    {A:ActualCountableColorPath I I Read}{B:Z→ActualCountableColorPath I I Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA) (k:ℕ):
    ActualOldNativeFixedCoeffMeasurable432 (A.pow k) (fun z=>(B z).pow k) (fun z=>(hA z).pow k):=by
  induction k with
  | zero=>exact actualOldNativeFixedCoeffConstMeasurable432 _
  | succ k ih=>exact actualOldNativeFixedCoeffMulMeasurable432 hA (fun z=>(hA z).pow k) hAm ih
theorem actualOldNativeFixedCoeffSeriesMeasurable432
    {A:ℕ→ActualCountableColorPath I J Read}{B:Z→ℕ→ActualCountableColorPath I J Read}
    (hA:∀z k,ActualOldNativeFixedCountableShape432 (A k) (B z k))
    (hAm:∀k,ActualOldNativeFixedCoeffMeasurable432 (A k) (fun z=>B z k) (fun z=>hA z k))
    (v w:ℕ→ℂ):
    ActualOldNativeFixedCoeffMeasurable432 (ActualCountableColorPath.series v A)
      (fun z=>ActualCountableColorPath.series w (B z)) (fun z=>series v w (hA z)):=by
  intro i j p a b
  change Measurable (fun z=>(w p.1 • (B z p.1).coeff i j ((hA z p.1).shape i j p.2)) a b)
  simp only [Matrix.smul_apply,smul_eq_mul]
  exact measurable_const.mul (hAm p.1 i j p.2 a b)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedCoeffMulMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedCoeffPowMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedCoeffSeriesMeasurable432
namespace Step17Source.Occupied.Marked
open ActualOldNativeFixedCountableShape432 MeasureTheory
noncomputable section
variable {Z I J Read:Type}[MeasurableSpace Z]
def actualOldNativeConditionalShape432(p:Prop)[Decidable p]
    {A C B D:ActualCountableColorPath I J Read}
    (hA:ActualOldNativeFixedCountableShape432 A B)(hC:ActualOldNativeFixedCountableShape432 C D):
    ActualOldNativeFixedCountableShape432 (if p then A else C) (if p then B else D):=by
  by_cases h:p
  · rw [if_pos h,if_pos h]
    exact hA
  · rw [if_neg h,if_neg h]
    exact hC
theorem actualOldNativeFixedCoeffConditionalMeasurable432(p:Prop)[dec:Decidable p]
    {A C:ActualCountableColorPath I J Read}{B D:Z→ActualCountableColorPath I J Read}
    (hA:∀z,ActualOldNativeFixedCountableShape432 A (B z))(hC:∀z,ActualOldNativeFixedCountableShape432 C (D z))
    (hAm:ActualOldNativeFixedCoeffMeasurable432 A B hA)(hCm:ActualOldNativeFixedCoeffMeasurable432 C D hC):
    ActualOldNativeFixedCoeffMeasurable432 (if p then A else C) (fun z=>if p then B z else D z)
      (fun z=>actualOldNativeConditionalShape432 p (hA z) (hC z)):=by
  by_cases hp:p
  · have he:p=True:=propext (iff_true_intro hp)
    subst p
    have hd:dec=isTrue True.intro:=Subsingleton.elim _ _
    subst dec
    exact hAm
  · have he:p=False:=propext (iff_false_intro hp)
    subst p
    have hd:dec=isFalse (fun h=>h):=Subsingleton.elim _ _
    subst dec
    exact hCm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFixedCoeffConditionalMeasurable432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851 MeasureTheory
noncomputable section
variable {Z I J Q R Read:Type}[MeasurableSpace Z]
theorem actualOldNativeHeldFixedShapeCoeffMeasurable432
    (A:ActualCountableColorPath I J Read)(B:Z→ActualCountableColorPath I J Read)
    (h:∀z,ActualOldNativeFixedCountableShape432 A (B z))
    (F:∀i j,Finset (A.Path i j))(f:Q≃I×Fin 3)(g:R≃J×Fin 3)
    (hm:ActualOldNativeFixedCoeffMeasurable432 A B h):
    ∀i j p,Measurable (fun z=>(actualOldNativeHeldFixedShapePath432 A B h F f g).coeff z i j p):=
  fun i j p=>hm (f i).1 (g j).1 p.1 (f i).2 (g j).2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFixedShapeCoeffMeasurable432
