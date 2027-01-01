import ActualPortEmuDressedSourceLight432
import ActualPortEmuMatterPair432
/-! Exact source-column expansion under the native upper/lower Fourier
reader. The original gain and AP winding are explicit; colors may rotate
only via the actual common Wilson transporter. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}

def actualPortEmuBareSigma432(J:Op (Single N))(y:Site N)(b:SpinIdx)(i:Slot):Single N→ℂ:=
  if b∉plusHalf then actualPortMarkedLowerReaderSource432 J (basisKet ((y,b),i))
  else actualPortMarkedUpperReaderSource432 (basisKet ((y,b),i))

theorem actualPortEmuUpperSourceLinear432(x:Ket (Single N))(a:ℂ):
    actualPortMarkedUpperReaderSource432 (a•x)=star a•actualPortMarkedUpperReaderSource432 x:=by
  funext i
  simp [actualPortMarkedUpperReaderSource432,star_mul']

theorem actualPortEmuUpperSourceSum432(f:Slot→Ket (Single N)):
    actualPortMarkedUpperReaderSource432 (∑i,f i)=∑i,actualPortMarkedUpperReaderSource432 (f i):=by
  funext i
  simp [actualPortMarkedUpperReaderSource432,star_sum]

theorem actualPortEmuLowerSourceLinear432(J:Op (Single N))(x:Ket (Single N))(a:ℂ):
    actualPortMarkedLowerReaderSource432 J (a•x)=a•actualPortMarkedLowerReaderSource432 J x:=by
  funext i
  simp only [actualPortMarkedLowerReaderSource432,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro q hq
  ring

theorem actualPortEmuLowerSourceSum432(J:Op (Single N))(f:Slot→Ket (Single N)):
    actualPortMarkedLowerReaderSource432 J (∑i,f i)=∑i,actualPortMarkedLowerReaderSource432 J (f i):=by
  funext i
  simp only [actualPortMarkedLowerReaderSource432,WithLp.ofLp_sum,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem actualPortEmuGainReal432(R:ℝ):star (actualPortEmuGain432 R)=actualPortEmuGain432 R:=by
  simp [actualPortEmuGain432]

theorem actualPortEmuSigmaDressing432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a:Cover×ActualPortEmuWingLight432):
    actualPortEmuSigmaEndpoint432 J o U t R a=
      (actualPortEmuGain432 R*wind o a.1) •
      ∑i:Slot,(if a.2.a∉plusHalf then (matter (actualPortEmuStem432 o a.1 a.2 U t)).val i a.2.x
        else star ((matter (actualPortEmuStem432 o a.1 a.2 U t)).val i a.2.x)) •
      actualPortEmuBareSigma432 J (o+wrap N a.1) a.2.a i:=by
  unfold actualPortEmuSigmaEndpoint432 actualPortEmuSign432 actualPortEmuEndpointKet432 actualPortEmuBareSigma432
  by_cases h:a.2.a∉plusHalf
  · simp [h,actualPortEmuLowerSourceLinear432,actualPortEmuLowerSourceSum432,actualPortEmuHub432,smul_smul]
  · simp [h,actualPortEmuUpperSourceLinear432,actualPortEmuUpperSourceSum432,actualPortEmuHub432,star_mul',actualPortEmuGainReal432,actualPortEmuWindReal432,smul_smul,mul_comm]

theorem actualPortEmuDressingScaleSquare432(o:Site N)(z:Cover)(R:ℝ)(hR:0≤R):
    (actualPortEmuGain432 R*wind o z)*(actualPortEmuGain432 R*wind o z)=(R:ℂ)^3:=by
  have h:=actualPortEmuGainSquare432 R hR
  rw [actualPortEmuGainReal432] at h
  calc
    _=(actualPortEmuGain432 R*actualPortEmuGain432 R)*(wind o z*wind o z):=by ring
    _=_:=by rw [h,actualPortEmuWindSquare432,mul_one]

end
end Paper
#print axioms Paper.actualPortEmuUpperSourceLinear432
#print axioms Paper.actualPortEmuUpperSourceSum432
#print axioms Paper.actualPortEmuLowerSourceLinear432
#print axioms Paper.actualPortEmuLowerSourceSum432
#print axioms Paper.actualPortEmuSigmaDressing432
#print axioms Paper.actualPortEmuDressingScaleSquare432
