import PairedWords.HighPlane
import PairedWords.Baryon
import PairedWords.LinkGenerator
import PairedWords.GaugeRead

/-! Write a positive-half polynomial as a finite sum of literal slot monomials in the half-period chart. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}

structure Basis (n : ℕ) [NeZero n] (a : Fin 4) (J : Type) where
  c : J → Config n → ℂ
  slots : J → List (Mode n a)
  inside : ∀ j, Interior a (c j)
  cont : ∀ j, Continuous (c j)

def highSlot (j : Mode n a) : Slot n := (roll h a j.1.val,j.2)

def lowSlot (j : Mode n a) : Slot n := (j.1.val,j.2)

def Basis.value (P : Basis n a J) (U : Config n) : Obs n :=
  ∑ j, P.c j ((chart h a).cfg U) • mon ((P.slots j).map (highSlot h))

def Basis.asObs (P : Basis n a J) : Observable n a J where
  coeff := P.c
  rows j := (P.slots j).map fun i => deltaRow i.1 i.2.1 i.2.2

def Express (h : EvenBox n) (a : Fin 4) (B : Config n → Obs n) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : Basis n a J), ∀ U, P.value h U = B U

variable {h} in
theorem Express.add (hb : Express h a B) (hc : Express h a C) :
    Express h a (fun U => B U + C U) := by
  obtain ⟨J,_,P,hP⟩ := hb
  obtain ⟨K,_,Q,hQ⟩ := hc
  let R : Basis n a (J ⊕ K) := {
    c := Sum.elim P.c Q.c
    slots := Sum.elim P.slots Q.slots
    inside := by rintro (i|j); exact P.inside i; exact Q.inside j
    cont := by rintro (i|j); exact P.cont i; exact Q.cont j }
  refine ⟨_,inferInstance,R,fun U => ?_⟩
  dsimp only
  rw [← hP,← hQ,Basis.value,Fintype.sum_sum_type]
  rfl

variable {h} in
theorem Express.scale (hb : Express h a B) (z : ℂ) :
    Express h a (fun U => z • B U) := by
  obtain ⟨J,_,P,hP⟩ := hb
  let R : Basis n a J := {
    c := fun j U => z * P.c j U
    slots := P.slots
    inside := fun j U V e => congrArg (z * ·) (P.inside j U V e)
    cont := fun j => continuous_const.mul (P.cont j) }
  refine ⟨_,inferInstance,R,fun U => ?_⟩
  dsimp only
  rw [← hP]
  simp only [R,Basis.value,mul_smul,Finset.smul_sum]

#print axioms PairedWords.Basis
#print axioms PairedWords.highSlot
#print axioms PairedWords.lowSlot
#print axioms PairedWords.Basis.value
#print axioms PairedWords.Basis.asObs
#print axioms PairedWords.Express
#print axioms PairedWords.Express.add
#print axioms PairedWords.Express.scale

end PairedWords
end
