import XuGap.ActualMagneticPathTransport
namespace XuGap.ActualNativeGaugeLift
noncomputable section
open XuGap.ActualMagneticPathTransport
variable {P D A:Type*} [AddCommGroup P] [NormedRing A]

def gaugeLink (step:D→P) (g:P→Aˣ) (U:P→D→A) (x:P) (a:D) : A :=
  (g x:A)*U x a*(↑((g (x+step a))⁻¹ : Aˣ):A)

/-- Actual endpoint frame change of every ordered lifted path,
including paths through a seam when its local frame is defined. -/
theorem pathGauge (step:D→P) (g:P→Aˣ) (U:P→D→A) (x:P) (l:List D) :
    pathTransport step (gaugeLink step g U) x l=
      (g x:A)*pathTransport step U x l*(↑((g (x+displacement step l))⁻¹ : Aˣ):A) := by
  induction l generalizing x with
  | nil=> simp [pathTransport,displacement]
  | cons a l ih=>
    rw [pathTransport,pathTransport,ih]
    unfold gaugeLink displacement
    simp only [List.map_cons,List.sum_cons,add_assoc]
    simp only [mul_assoc]
    have he : (↑((g (x+step a))⁻¹ : Aˣ):A)*(g (x+step a):A)=1 := by simp
    rw [←mul_assoc (↑((g (x+step a))⁻¹ : Aˣ):A) (g (x+step a):A),he,one_mul]

#print axioms pathGauge
end
end XuGap.ActualNativeGaugeLift
