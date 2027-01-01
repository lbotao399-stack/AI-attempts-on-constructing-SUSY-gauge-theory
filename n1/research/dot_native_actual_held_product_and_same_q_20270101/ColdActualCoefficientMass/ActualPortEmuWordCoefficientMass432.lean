import ActualPortEmuPhysicalPreTerms432
import ActualPortOriginalDressedCoeffBound432
/-! Exact finite coefficient l1 budget of literal weighted source lists.
Duplicates and ordered tags are retained. The coefficient mass is not an
analytic derivative or continuum estimate. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000

def actualPortEmuWordCoeffMass432(l:List ActualPortEmuWordTerm432):ℝ:=(l.map fun a=>‖a.1‖).sum

theorem actualPortEmuWordCoeffMassNonneg432(l:List ActualPortEmuWordTerm432):0≤actualPortEmuWordCoeffMass432 l:=by
  induction l with
  | nil=>simp [actualPortEmuWordCoeffMass432]
  | cons a l ih=>exact add_nonneg (norm_nonneg _) ih

theorem actualPortEmuWordCoeffMassAppend432(a b:List ActualPortEmuWordTerm432):
    actualPortEmuWordCoeffMass432 (a++b)=actualPortEmuWordCoeffMass432 a+actualPortEmuWordCoeffMass432 b:=by
  simp [actualPortEmuWordCoeffMass432,List.map_append,List.sum_append]

theorem actualPortEmuWordCoeffMassScale432(c:ℂ)(l:List ActualPortEmuWordTerm432):
    actualPortEmuWordCoeffMass432 (actualPortEmuWordPolyScale432 c l)=‖c‖*actualPortEmuWordCoeffMass432 l:=by
  induction l with
  | nil=>simp [actualPortEmuWordCoeffMass432,actualPortEmuWordPolyScale432]
  | cons a l ih=>
    change ‖c*a.1‖+actualPortEmuWordCoeffMass432 (actualPortEmuWordPolyScale432 c l)=
      ‖c‖*(‖a.1‖+actualPortEmuWordCoeffMass432 l)
    rw [norm_mul,ih,mul_add]

theorem actualPortEmuWordCoeffMassFlatMap432 {I:Type*}(l:List I)(F:I→List ActualPortEmuWordTerm432):
    actualPortEmuWordCoeffMass432 (l.flatMap F)=(l.map fun i=>actualPortEmuWordCoeffMass432 (F i)).sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change actualPortEmuWordCoeffMass432 (F a++l.flatMap F)=_
    rw [actualPortEmuWordCoeffMassAppend432,ih] <;> rfl

theorem actualPortEmuWordCoeffMassMulTerm432(a:ActualPortEmuWordTerm432)(b:List ActualPortEmuWordTerm432):
    actualPortEmuWordCoeffMass432 (b.map (actualPortEmuWordTermMul432 a))=‖a.1‖*actualPortEmuWordCoeffMass432 b:=by
  induction b with
  | nil=>simp [actualPortEmuWordCoeffMass432]
  | cons x b ih=>
    change ‖a.1*x.1‖+actualPortEmuWordCoeffMass432 (b.map (actualPortEmuWordTermMul432 a))=
      ‖a.1‖*(‖x.1‖+actualPortEmuWordCoeffMass432 b)
    rw [norm_mul,ih,mul_add]

theorem actualPortEmuWordCoeffMassMul432(a b:List ActualPortEmuWordTerm432):
    actualPortEmuWordCoeffMass432 (actualPortEmuWordPolyMul432 a b)=
      actualPortEmuWordCoeffMass432 a*actualPortEmuWordCoeffMass432 b:=by
  induction a with
  | nil=>simp [actualPortEmuWordPolyMul432,actualPortEmuWordCoeffMass432]
  | cons x a ih=>
    change actualPortEmuWordCoeffMass432 (b.map (actualPortEmuWordTermMul432 x)++actualPortEmuWordPolyMul432 a b)=
      (‖x.1‖+actualPortEmuWordCoeffMass432 a)*actualPortEmuWordCoeffMass432 b
    rw [actualPortEmuWordCoeffMassAppend432,actualPortEmuWordCoeffMassMulTerm432,ih,add_mul]

theorem actualPortEmuWordCoeffMassFinSum432 {I:Type*}[Fintype I](F:I→List ActualPortEmuWordTerm432):
    actualPortEmuWordCoeffMass432 (actualPortEmuPreWordPolySum432 F)=∑i,actualPortEmuWordCoeffMass432 (F i):=by
  unfold actualPortEmuPreWordPolySum432
  rw [actualPortEmuWordCoeffMassFlatMap432,Finset.sum_map_toList]

variable {m B:Side}
theorem actualPortOriginalDressedGenMassBound432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(a:Slot)(ord:Lattice.Order):
    actualPortEmuWordCoeffMass432 (actualPortOriginalDressedTargetGenTerms432 X o U t R z b a ord)≤36:=by
  unfold actualPortEmuWordCoeffMass432 actualPortOriginalDressedTargetGenTerms432
  dsimp only
  rw [List.map_map,Finset.sum_map_toList]
  simp only [Function.comp_apply]
  calc
    _≤∑ _p:SpinIdx×Slot,(3:ℝ):=by
      apply sum_le_sum
      intro p hp
      exact actualPortOriginalDressedCoeffNorm432 X ((travel U (node o) (leap z ord))⁻¹*t)
        (o+wrap (CSide m B) z) p.1 p.2 ((o+wrap (CSide m B) z,b),a)
    _=_:=by norm_num [SpinIdx,Slot,Sheet,Fintype.card_prod]

theorem actualPortPhysicalDressedIntertwinerEntry432(a b:Fin 3):
    ‖actualPortAdjointLightMajoranaIntertwiner432 a b‖≤1:=by
  exact (norm_entry actualPortAdjointLightMajoranaIntertwiner432 a b).trans_eq
    (CStarRing.norm_of_mem_unitary actualPortMajoranaColorUnit432.property)

theorem actualPortPhysicalPreDressedGenMassBound432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(c:Fin 3)(ord:Lattice.Order):
    actualPortEmuWordCoeffMass432 (actualPortPhysicalPreDressedGenTerms432 X o U t R z b c ord)≤108:=by
  unfold actualPortPhysicalPreDressedGenTerms432
  rw [actualPortEmuWordCoeffMassFinSum432]
  simp_rw [actualPortEmuWordCoeffMassScale432]
  calc
    _≤∑ _a:Fin 3,(36:ℝ):=by
      apply sum_le_sum
      intro a ha
      exact (mul_le_mul (actualPortPhysicalDressedIntertwinerEntry432 c a)
        (actualPortOriginalDressedGenMassBound432 X o U t R z b (0,a) ord)
        (actualPortEmuWordCoeffMassNonneg432 _) (by norm_num:0≤(1:ℝ))).trans_eq (by ring)
    _=_:=by norm_num
end
end Paper
#print axioms Paper.actualPortEmuWordCoeffMassNonneg432
#print axioms Paper.actualPortEmuWordCoeffMassAppend432
#print axioms Paper.actualPortEmuWordCoeffMassScale432
#print axioms Paper.actualPortEmuWordCoeffMassFlatMap432
#print axioms Paper.actualPortEmuWordCoeffMassMulTerm432
#print axioms Paper.actualPortEmuWordCoeffMassMul432
#print axioms Paper.actualPortEmuWordCoeffMassFinSum432
#print axioms Paper.actualPortOriginalDressedGenMassBound432
#print axioms Paper.actualPortPhysicalDressedIntertwinerEntry432
#print axioms Paper.actualPortPhysicalPreDressedGenMassBound432
