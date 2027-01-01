import ActualAnalyticLaurentLiftContour432
import Mathlib.Tactic

/-! Literal actual hyperoctahedral cohomological action: normalized
edge phase, sorted face insertion phase and true signed momentum.
The permutation parity is a finite integer identity, separated
from complex analytic scalar arithmetic. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistFaceOrientInt432 (σ:Equiv.Perm (Fin 4))(I:Finset (Fin 4)):ℤ:=
  (-1:ℤ)^(∑i∈I,∑j∈I,if i<j ∧ σ j<σ i then (1:ℕ) else 0)

def actualHistInsertSignInt432 (a:Fin 4)(I:Finset (Fin 4)):ℤ:=
  (-1:ℤ)^((I.filter (fun b=>b<a)).card)

theorem actualHistFaceOrientInsert432 (σ:Equiv.Perm (Fin 4))(I:Finset (Fin 4))
    (a:Fin 4)(ha:a∉I):
    actualHistFaceOrientInt432 σ (insert a I)*actualHistInsertSignInt432 a I=
      actualHistInsertSignInt432 (σ a) (I.image σ)*actualHistFaceOrientInt432 σ I:=by
  revert σ I a
  decide

def actualHistAxisPhase432 (σ:HistSignedCoord)(p:HistMomentum)(a:Fin 4):ℂ:=
  histAxisSign σ a*Complex.exp (-Complex.I*(if σ.2 a then p a else 0))

theorem actualHistAxisQCovariance432 (σ:HistSignedCoord)(p:HistMomentum)(a:Fin 4):
    histQ (histSignedMomentum σ p) (σ.1 a)=actualHistAxisPhase432 σ p a*histQ p a:=by
  unfold histQ histSignedMomentum actualHistAxisPhase432 histAxisSign
  simp only [Equiv.symm_apply_apply]
  by_cases h:σ.2 a
  · simp [h,←Complex.exp_neg]
    rw [Complex.exp_neg]
    have hn:Complex.exp (Complex.I*p a)≠0:=Complex.exp_ne_zero _
    field_simp [hn]
    ring
  · simp [h]

theorem actualHistFacePhaseFactor432 (σ:HistSignedCoord)(p:HistMomentum)
    (I:Finset (Fin 4)):
    histFaceSignedPhase σ p I =
      (actualHistFaceOrientInt432 σ.1 I:ℂ)*∏a∈I,actualHistAxisPhase432 σ p a:=by
  unfold histFaceSignedPhase actualHistFaceOrientInt432 actualHistAxisPhase432
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,Finset.prod_mul_distrib,
    ←Complex.exp_sum,←Finset.mul_sum,mul_assoc]

theorem actualHistFaceSignedInsert432 (σ:HistSignedCoord)(p:HistMomentum)
    (I:Finset (Fin 4))(a:Fin 4)(ha:a∉I):
    histFaceSignedPhase σ p (insert a I)*(actualHistInsertSignInt432 a I:ℂ)=
      (actualHistInsertSignInt432 (σ.1 a) (I.image σ.1):ℂ)*
        histFaceSignedPhase σ p I*actualHistAxisPhase432 σ p a:=by
  rw [actualHistFacePhaseFactor432,actualHistFacePhaseFactor432,Finset.prod_insert ha]
  have h:=congrArg (fun n:ℤ=>(n:ℂ)) (actualHistFaceOrientInsert432 σ.1 I a ha)
  simp only [Int.cast_mul] at h
  calc
    _=((actualHistFaceOrientInt432 σ.1 (insert a I):ℂ)*(actualHistInsertSignInt432 a I:ℂ))*
       (actualHistAxisPhase432 σ p a*∏b∈I,actualHistAxisPhase432 σ p b):=by ring
    _=_:=by rw [h]; ring

theorem actualHistAxisPhaseUnit432 (σ:HistSignedCoord)(p:HistMomentum)(a:Fin 4):
    actualHistAxisPhase432 σ p a*actualHistAxisPhase432 σ (-p) a=1:=by
  unfold actualHistAxisPhase432 histAxisSign
  by_cases h:σ.2 a <;> simp [h,Pi.neg_apply]
  rw [←Complex.exp_add]
  ring_nf
  simp

theorem actualHistFaceOrientSquare432 (σ:Equiv.Perm (Fin 4))(I:Finset (Fin 4)):
    actualHistFaceOrientInt432 σ I*actualHistFaceOrientInt432 σ I=1:=by
  unfold actualHistFaceOrientInt432
  rw [←pow_add]
  rw [←two_mul]
  simp [pow_mul]

theorem actualHistFacePhaseSharp432 (σ:HistSignedCoord)(p:HistMomentum)
    (I:Finset (Fin 4)):
    histFaceSignedPhase σ p I*histFaceSignedPhase σ (-p) I=1:=by
  rw [actualHistFacePhaseFactor432,actualHistFacePhaseFactor432]
  calc
    _=((actualHistFaceOrientInt432 σ.1 I:ℂ)*(actualHistFaceOrientInt432 σ.1 I:ℂ))*
      (∏a∈I,actualHistAxisPhase432 σ p a*actualHistAxisPhase432 σ (-p) a):=by
        rw [Finset.prod_mul_distrib]
        ring
    _=1:=by
      rw [←Int.cast_mul,actualHistFaceOrientSquare432,Int.cast_one]
      simp_rw [actualHistAxisPhaseUnit432]
      simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistFaceSignedInsert432
#print axioms Step17Source.Occupied.HardTwo.actualHistFacePhaseSharp432
