import ActualPortEmuSigmaDressing432
import ActualPortEmuPairContraction432
/-! Actual common-path gauge-invariant local chiral bilinear read:
the physical fine Wilson transporter and AP wind cancel precisely in
the invariant color contraction, and the original gain survives as R³.
Only same chirality and same endpoint/path are asserted. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}

theorem actualPortEmuScalePair432{A:Type*}[Ring A][Algebra ℂ A]
    (F:Op Slot)(c:ℂ)(X Y:Slot→A):
    ∑i,∑j,F i j • ((c•X i)*(c•Y j))=(c*c)•∑i,∑j,F i j•(X i*Y j):=by
  simp_rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  congr 1
  ring

def actualPortEmuDressedSigmaLeg432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(c:Slot)(ord:Lattice.Order):actualPortGrass432 (Single N):=
  ExteriorAlgebra.ι ℂ (actualPortEmuSigmaEndpoint432 J o U t R (z,⟨b,c,ord⟩))

def actualPortEmuBareSigmaLeg432(J:Op (Single N))(y:Site N)(b:SpinIdx)(i:Slot):actualPortGrass432 (Single N):=
  ExteriorAlgebra.ι ℂ (actualPortEmuBareSigma432 J y b i)

theorem actualPortEmuDressedSigmaLegExpand432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(c:Slot)(ord:Lattice.Order):
    actualPortEmuDressedSigmaLeg432 J o U t R z b c ord=
      (actualPortEmuGain432 R*wind o z) •
        ∑i:Slot,(if b∉plusHalf then (matter ((travel U (node o) (leap z ord))⁻¹*t)).val i c
          else star ((matter ((travel U (node o) (leap z ord))⁻¹*t)).val i c)) •
          actualPortEmuBareSigmaLeg432 J (o+wrap N z) b i:=by
  unfold actualPortEmuDressedSigmaLeg432 actualPortEmuBareSigmaLeg432
  rw [actualPortEmuSigmaDressing432,map_smul,map_sum]
  simp_rw [map_smul]
  rfl

theorem actualPortEmuChiralPairSource432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(hR:0≤R)
    (z:Cover)(b c:SpinIdx)(ord:Lattice.Order)(u:Ket Aux)
    (hchir:(b∉plusHalf)↔(c∉plusHalf)):
    (∑ a,∑ d,Pair.fullM u a d •
      (actualPortEmuDressedSigmaLeg432 J o U t R z b a ord*
        actualPortEmuDressedSigmaLeg432 J o U t R z c d ord))=
      (R:ℂ)^3 • ∑ i,∑ j,Pair.fullM u i j •
        (actualPortEmuBareSigmaLeg432 J (o+wrap N z) b i*
          actualPortEmuBareSigmaLeg432 J (o+wrap N z) c j):=by
  simp_rw [actualPortEmuDressedSigmaLegExpand432]
  by_cases hb:b∉plusHalf
  · have hc:=hchir.mp hb
    simp only [hb,hc,not_false_eq_true,if_true]
    rw [actualPortEmuScalePair432,actualPortEmuDressingScaleSquare432 o z R hR,
      actualPortEmuMatterPairContraction432]
  · have hc:c∈plusHalf:=by by_contra hn;exact hb (hchir.mpr hn)
    simp only [hb,hc,not_true_eq_false,if_false]
    rw [actualPortEmuScalePair432,actualPortEmuDressingScaleSquare432 o z R hR,
      actualPortEmuMatterConjugatePairContraction432]
end
end Paper
#print axioms Paper.actualPortEmuScalePair432
#print axioms Paper.actualPortEmuDressedSigmaLegExpand432
#print axioms Paper.actualPortEmuChiralPairSource432
