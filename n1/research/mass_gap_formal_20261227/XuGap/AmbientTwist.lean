import XuGap.AmbientNet

/-!
# Untwisted even part and twisted odd part commute with the opposite algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O V : Set Momentum} {X Y : H →L[ℂ] H}

variable (N : AmbientNet F)

theorem AmbientNet.graded_pair (o : IsOpen O) (v : IsOpen V) (h : apart O V)
    (hx : X ∈ N.alg O) (hy : Y ∈ N.alg V) {p : Bool} (hp : F.grade.matches X p) :
    Commute X (F.grade.evenPart Y) ∧ Commute X (F.grade.sign * F.grade.oddPart Y) := by
  have a := N.localPair O V o v h X hx _ (N.even v hy) p false hp
    (F.grade.evenPart_matches Y)
  have b := N.localPair O V o v h X hx _ (N.odd v hy) p true hp
    (F.grade.oddPart_matches Y)
  constructor
  · exact show X * F.grade.evenPart Y = F.grade.evenPart Y * X from by simpa using a
  show X * (F.grade.sign * F.grade.oddPart Y) = F.grade.sign * F.grade.oddPart Y * X
  rw [← mul_assoc,hp,mul_assoc,b,mul_assoc]
  cases p <;> simp [Grading.output]

theorem AmbientNet.twisted (o : IsOpen O) (v : IsOpen V) (h : apart O V)
    (hx : X ∈ N.alg O) (hy : Y ∈ N.alg V) :
    Commute X (F.grade.evenPart Y) ∧ Commute X (F.grade.sign * F.grade.oddPart Y) := by
  have a := N.graded_pair o v h (N.even o hx) hy (F.grade.evenPart_matches X)
  have b := N.graded_pair o v h (N.odd o hx) hy (F.grade.oddPart_matches X)
  rw [← F.grade.parts X]
  exact ⟨a.1.add_left b.1,a.2.add_left b.2⟩

#print axioms XuGap.AmbientNet.graded_pair
#print axioms XuGap.AmbientNet.twisted

end XuGap
