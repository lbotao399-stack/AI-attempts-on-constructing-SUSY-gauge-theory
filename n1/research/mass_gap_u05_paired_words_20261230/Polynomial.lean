import PairedWords.Pairing
import PairedWords.Local
import PairedWords.Partial

/-! A positive-half polynomial and its order-sensitive reflected partner. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A B : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedRing B] [NormedAlgebra ℂ B]
variable {J K : Type} [Fintype J] [Fintype K]

structure Poly (n : ℕ) (a : Fin 4) (J : Type) where
  coeff : J → Config n → ℂ
  words : J → List (Row (Mode n a))

def Poly.Inside [NeZero n] (P : Poly n a J) : Prop :=
  ∀ j, Interior a (P.coeff j)

def front (P : Poly n a J) (F : Fermions (Slot n) A) (U : Config n) : A :=
  ∑ j, P.coeff j U • listOp F (P.words j)

def rear [NeZero n] (P : Poly n a J) (F : Fermions (Slot n) A) (U : Config n) : A :=
  ∑ j, conj (P.coeff j (mirror a U)) •
    (eta (oddList (P.words j)) • antiOp F (P.words j))

def output (P : Poly n a J) (U : Config n) : Carrier (Mode n a) :=
  lines occHalf (fun j => P.coeff j U) P.words

variable [NeZero n]

theorem front_glue (P : Poly n a J) (hp : P.Inside)
    (hn : EvenBox n) (U V : Config n) :
    front P (physical hn a) (paste a U V) =
      direct (fun j => P.coeff j U) P.words := by
  exact Finset.sum_congr rfl fun j _ => by rw [(hp j).left hn,op_left]

theorem rear_glue (P : Poly n a J) (hp : P.Inside)
    (hn : EvenBox n) (U V : Config n) :
    rear P (physical hn a) (paste a U V) =
      reflected (fun j => P.coeff j V) P.words := by
  exact Finset.sum_congr rfl fun j _ => by rw [(hp j).right hn,op_right]

theorem pair_glue (P : Poly n a J) (Q : Poly n a K) (hp : P.Inside) (hq : Q.Inside)
    (hn : EvenBox n) (U V : Config n) (X : Carrier (Mode n a)) :
    (rear P (physical hn a) (paste a U V) * front Q (physical hn a) (paste a U V))
      X occHalf occHalf = both (output Q U) (output P V) X occHalf occHalf := by
  rw [rear_glue P hp hn,front_glue Q hq hn,ContinuousLinearMap.mul_apply,row_sum]
  rfl

#print axioms PairedWords.Poly
#print axioms PairedWords.Poly.Inside
#print axioms PairedWords.front
#print axioms PairedWords.rear
#print axioms PairedWords.output
#print axioms PairedWords.front_glue
#print axioms PairedWords.rear_glue
#print axioms PairedWords.pair_glue

end PairedWords
end
