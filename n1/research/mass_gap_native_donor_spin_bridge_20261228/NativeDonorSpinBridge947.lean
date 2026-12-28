import XuGap.MagneticSpin947
namespace XuGap.NativeDonorSpinBridge947
noncomputable section
open Complex
open scoped InnerProductSpace
open XuGap.MagneticSpin947

/-- Literal spin matrices of upstream OpenAI-chiral-20261115
986dd35e0c0c930b90b0cd5886fb066ff7126be0 YM/CF/Lattice/Cliff.lean.
The original Word P_+ is the +1 eigenspace of this donor grading. -/
def donorGamma (i:Fin 4) (v:Spin):Spin:=![
  !₂[-Complex.I*v 3,-Complex.I*v 2,Complex.I*v 1,Complex.I*v 0],
  !₂[-v 3,v 2,v 1,-v 0],
  !₂[-Complex.I*v 2,Complex.I*v 3,Complex.I*v 0,-Complex.I*v 1],
  !₂[v 2,v 3,v 0,v 1]] i

def donorGrading (v:Spin):Spin:=!₂[v 0,v 1,-v 2,-v 3]
def donorJ (v:Spin):Spin:=!₂[star (v 1),-star (v 0),star (v 3),-star (v 2)]

/-- Explicit unitary intertwiner from our product oscillator gamma
basis to the literal original donor spin basis. -/
def bridge (v:Spin):Spin:=!₂[-Complex.I*v 1,-Complex.I*v 2,v 0,v 3]
def unbridge (v:Spin):Spin:=!₂[v 2,Complex.I*v 0,Complex.I*v 1,v 3]

theorem bridge_inverse (v:Spin):bridge (unbridge v)=v ∧ unbridge (bridge v)=v:=by
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [bridge,unbridge,←mul_assoc,Complex.I_mul_I]

theorem bridge_inner (v w:Spin):⟪bridge v,bridge w⟫_ℂ=⟪v,w⟫_ℂ:=by
  simp [bridge,PiLp.inner_apply,RCLike.inner_apply',Fin.sum_univ_four]
  ring_nf
  simp [Complex.I_sq]

theorem bridge_gamma (i:Fin 4) (v:Spin):donorGamma i (bridge v)=bridge (gamma i v):=by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j
  · change -Complex.I * (v 3) = -Complex.I * (v 3)
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (v 0) = -Complex.I * (v 0)
    simp [←mul_assoc,Complex.I_mul_I]
  · change Complex.I * (-Complex.I * (v 2)) = v 2
    simp [←mul_assoc,Complex.I_mul_I]
  · change Complex.I * (-Complex.I * (v 1)) = v 1
    simp [←mul_assoc,Complex.I_mul_I]
  · change -(v 3) = -Complex.I * (-Complex.I * (v 3))
    simp [←mul_assoc,Complex.I_mul_I]
  · change v 0 = -Complex.I * (Complex.I * (v 0))
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (v 2) = -Complex.I * (v 2)
    simp [←mul_assoc,Complex.I_mul_I]
  · change -(-Complex.I * (v 1)) = Complex.I * (v 1)
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (v 0) = -Complex.I * (v 0)
    simp [←mul_assoc,Complex.I_mul_I]
  · change Complex.I * (v 3) = -Complex.I * (-(v 3))
    simp [←mul_assoc,Complex.I_mul_I]
  · change Complex.I * (-Complex.I * (v 1)) = v 1
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (-Complex.I * (v 2)) = -(v 2)
    simp [←mul_assoc,Complex.I_mul_I]
  · change v 0 = -Complex.I * (Complex.I * (v 0))
    simp [←mul_assoc,Complex.I_mul_I]
  · change v 3 = -Complex.I * (Complex.I * (v 3))
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (v 1) = -Complex.I * (v 1)
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (v 2) = -Complex.I * (v 2)
    simp [←mul_assoc,Complex.I_mul_I]

theorem chirality_slots (v:Spin):chirality v=!₂[-v 0,v 1,v 2,-v 3]:=by
  apply PiLp.ext
  intro i
  fin_cases i
  · change Complex.I * (Complex.I * (v 0)) = -(v 0)
    simp [←mul_assoc,Complex.I_mul_I]
  · change Complex.I * (-Complex.I * (v 1)) = v 1
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (-(-Complex.I * (v 2))) = v 2
    simp [←mul_assoc,Complex.I_mul_I]
  · change -Complex.I * (-(Complex.I * (v 3))) = -(v 3)
    simp [←mul_assoc,Complex.I_mul_I]

theorem bridge_grading (v:Spin):donorGrading (bridge v)=bridge (chirality v):=by
  rw [chirality_slots]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [donorGrading,bridge]

theorem bridge_J (v:Spin):donorJ (bridge v)=bridge (spinJ v):=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [donorJ,bridge,spinJ]

/-- Orientation reversing Pin lift of reflection in original
coordinate 3 (axis index2): S=Γ gamma_3. This is necessary, not a
choice of chirality label; our positive (m,n) ground before
reflection is in the donor minus sector. -/
def reflectSpin (v:Spin):Spin:=!₂[-v 1,v 0,-v 3,v 2]
def reflectSign (i:Fin 4):ℂ:=if i=2 then -1 else 1

theorem reflectSpin_square (v:Spin):reflectSpin (reflectSpin v)= -v:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [reflectSpin]

theorem reflectSpin_inner (v w:Spin):⟪reflectSpin v,reflectSpin w⟫_ℂ=⟪v,w⟫_ℂ:=by
  simp [reflectSpin,PiLp.inner_apply,RCLike.inner_apply',Fin.sum_univ_four]
  ring_nf

theorem reflectSpin_gamma (i:Fin 4) (v:Spin):
    gamma i (reflectSpin v)=reflectSign i • reflectSpin (gamma i v):=by
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j
  · change -(v 3) = (1:ℂ) * (-(v 3))
    simp
  · change v 2 = (1:ℂ) * (v 2)
    simp
  · change -(v 1) = (1:ℂ) * (-(v 1))
    simp
  · change v 0 = (1:ℂ) * (v 0)
    simp
  · change -Complex.I * (-(v 3)) = (1:ℂ) * (-(-Complex.I * (v 3)))
    simp
  · change -Complex.I * (v 2) = (1:ℂ) * (-Complex.I * (v 2))
    simp
  · change Complex.I * (-(v 1)) = (1:ℂ) * (-(Complex.I * (v 1)))
    simp
  · change Complex.I * (v 0) = (1:ℂ) * (Complex.I * (v 0))
    simp
  · change v 0 = (-1:ℂ) * (-(v 0))
    simp
  · change -(v 1) = (-1:ℂ) * (v 1)
    simp
  · change -(v 2) = (-1:ℂ) * (-(-(v 2)))
    simp
  · change -(-(v 3)) = (-1:ℂ) * (-(v 3))
    simp
  · change -Complex.I * (v 0) = (1:ℂ) * (-(Complex.I * (v 0)))
    simp
  · change Complex.I * (-(v 1)) = (1:ℂ) * (-Complex.I * (v 1))
    simp
  · change Complex.I * (v 2) = (1:ℂ) * (-(-Complex.I * (v 2)))
    simp
  · change -Complex.I * (-(v 3)) = (1:ℂ) * (Complex.I * (v 3))
    simp

theorem reflectSpin_chirality (v:Spin):chirality (reflectSpin v)= -reflectSpin (chirality v):=by
  rw [chirality_slots,chirality_slots]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [reflectSpin]

theorem reflectSpin_J (v:Spin):spinJ (reflectSpin v)=reflectSpin (spinJ v):=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ,reflectSpin]

/-- Reflected actual oscillator ground in slots0,3 occupies donor
P_+ exactly, with no relabeling of the original chiral field. -/
theorem reflected_ground_donor_plus (v:Spin) (h1:v 1=0) (h2:v 2=0):
    donorGrading (bridge (reflectSpin v))=bridge (reflectSpin v):=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [donorGrading,bridge,reflectSpin,h1,h2]

theorem unreflected_ground_donor_minus (v:Spin) (h1:v 1=0) (h2:v 2=0):
    donorGrading (bridge v)= -bridge v:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [donorGrading,bridge,h1,h2]

end
end XuGap.NativeDonorSpinBridge947
#print axioms XuGap.NativeDonorSpinBridge947.bridge_inverse
#print axioms XuGap.NativeDonorSpinBridge947.bridge_inner
#print axioms XuGap.NativeDonorSpinBridge947.bridge_gamma
#print axioms XuGap.NativeDonorSpinBridge947.chirality_slots
#print axioms XuGap.NativeDonorSpinBridge947.bridge_grading
#print axioms XuGap.NativeDonorSpinBridge947.bridge_J
#print axioms XuGap.NativeDonorSpinBridge947.reflectSpin_square
#print axioms XuGap.NativeDonorSpinBridge947.reflectSpin_inner
#print axioms XuGap.NativeDonorSpinBridge947.reflectSpin_gamma
#print axioms XuGap.NativeDonorSpinBridge947.reflectSpin_chirality
#print axioms XuGap.NativeDonorSpinBridge947.reflectSpin_J
#print axioms XuGap.NativeDonorSpinBridge947.reflected_ground_donor_plus
#print axioms XuGap.NativeDonorSpinBridge947.unreflected_ground_donor_minus
