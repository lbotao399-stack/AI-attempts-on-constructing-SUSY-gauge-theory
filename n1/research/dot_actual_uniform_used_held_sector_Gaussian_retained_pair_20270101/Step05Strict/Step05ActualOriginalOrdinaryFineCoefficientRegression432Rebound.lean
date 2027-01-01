import Step05ActualOriginalOrdinaryDirectFineClassicalJet432Rebound
import Step05ActualRawTopPhysicalScalarCoefficient432

/-! Exact coefficient regression on the actual direct ordinary
physical scalar row, not a generic synthetic F/E matrix. Both
native degree3 and degree4 expressions have no free implicit
site/color binder. Each physical face includes all three
colors and the direct Wilson chord quartic once. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopOrdinaryPhysicalFineFzero432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(p:HistTwo)(a:Fin 3):
    rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,a) 0=0:=by
  exact rawTopPhysicalFaceCoeffZero432 A x (orderedFaceAxis p 0) (orderedFaceAxis p 1) a

theorem rawTopOrdinaryPhysicalFineEzero432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val)(x:Site N.val)(p:HistTwo)(a:Fin 3):
    rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,a) 0=0:=by
  simp [rawTopOrdinaryPhysicalFineTaylorE432,rawTopPhysicalCovFaceCoeffZero432]

def rawTopOriginalNativeFineCoefficient432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val)(k:ℕ):ℝ:=
  ∑x:Site N.val,∑p:HistTwo,
    (row.cdfine*rawTopPhysicalWilsonHalfCoeff432
      (fun n a=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,a) n) k+
     rawTopPhysicalColorSquareCoeff432
      (fun n a=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,a) n) k/2)

theorem rawTopOriginalNativeFineCubicCoefficient432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val):
    rawTopOriginalNativeFineCoefficient432 N steps row A 3=
      rawTopOrdinaryFineP3Channel432 N steps row A:=by
  unfold rawTopOriginalNativeFineCoefficient432 rawTopOrdinaryFineP3Channel432
  rw [Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo×Fin 3)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 3)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [rawTopPhysicalWilsonHalfThree432 _ (rawTopOrdinaryPhysicalFineFzero432 N A x p),
    rawTopPhysicalColorSquareThree432 _ (rawTopOrdinaryPhysicalFineEzero432 N steps row A x p)]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem rawTopOriginalNativeFineQuarticCoefficient432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val):
    rawTopOriginalNativeFineCoefficient432 N steps row A 4=
      rawTopOrdinaryFineP4Channel432 N steps row A:=by
  unfold rawTopOriginalNativeFineCoefficient432 rawTopOrdinaryFineP4Channel432
  rw [Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo×Fin 3),
    Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo),
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 3),
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [rawTopPhysicalWilsonHalfFour432 _ (rawTopOrdinaryPhysicalFineFzero432 N A x p),
    rawTopPhysicalColorSquareFour432 _ (rawTopOrdinaryPhysicalFineEzero432 N steps row A x p)]
  let F:=fun k a=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,a) k
  let E:=fun k a=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,a) k
  let f:=fun a:Fin 3=>F 1 a*F 3 a+(1/2:ℝ)*(F 2 a)^2
  let g:=fun a:Fin 3=>E 1 a*E 3 a+(1/2:ℝ)*(E 2 a)^2
  let z:ℝ:=(∑a:Fin 3,(F 1 a)^2)^2
  change row.cdfine*((∑a,f a)+(1/8:ℝ)*z)+(∑a,g a)=
    (∑a:Fin 3,(row.cdfine*f a+E 1 a*E 3 a+(1/2:ℝ)*(E 2 a)^2))+row.cdfine/8*z
  calc
    _ = (row.cdfine*(∑a,f a)+(∑a,g a))+row.cdfine/8*z:=by ring
    _ = _ :=by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      dsimp [g]
      ring

end Step17Source.Occupied.Marked
#check Step17Source.Occupied.Marked.rawTopOrdinaryFineP3Channel432
#check Step17Source.Occupied.Marked.rawTopOrdinaryFineP4Channel432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalNativeFineCubicCoefficient432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalNativeFineQuarticCoefficient432
