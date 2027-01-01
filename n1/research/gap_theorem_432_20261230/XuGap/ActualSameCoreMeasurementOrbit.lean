import XuGap.ActualMeasurementOrbit
import XuGap.ActualSameCoreWard

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)

variable (grade : Grading T.resolution.smooth)

variable (r : ℝ) (hr : 0< r) (f : ShortSeed (1/16))

variable (F Fadj : Module.End ℂ T.resolution.smooth)

variable (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(Fadj y:H)⟫_ℂ)

variable (regF : EnergyRegular (actualN T) F) (regG : EnergyRegular (actualN T) Fadj)

variable (hP : ∀ j, IsTranslationGenerator T j (G.P j))

variable (hSpin : ∀ x z v, G.spin z (T.translate x v)=T.translate x (G.spin z v))

variable (hGrade : ∀ x v, grade.core (T.translate x v)=T.translate x (grade.core v))

variable (p : Bool)

variable (hPar : grade.core*F=if p then -(F*grade.core) else F*grade.core)

variable (hParG : grade.core*Fadj=if p then -(Fadj*grade.core) else Fadj*grade.core)

def actualSameCoreMeasurementOrbit (hLocal : ActualSameCoreLocality T G r F Fadj p)
    (e : ℝ) (he : 0<e) (t : ℝ) (ht : 0<t) (pCut : EnergyCut (G.P 0) T.cut) :
    MeasurementOrbit grade pCut he hr 24 (actualSlopeCost f.f)
      (T.moving (T.average r ((actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect t) f.f) e r) := by
  let A := actualSameCoreReading T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht
  have hA : A.op=T.average r ((actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect t) f.f :=
    actualSameCoreReading_op T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht
  rw [← hA]
  exact actualMeasurementOrbit T G grade (fun x v => actualGenerator_translate T (hP 0) x v)
    (fun x v => by rw [actualSuperalgebra_shiftEnergy T G hP,actualN_translate T])
    hGrade hSpin hr A
    (actualSameCoreWard T G grade r hr f F Fadj hF regF regG hP hSpin hGrade p hPar hParG hLocal t ht)
    pCut he (fun z => actualSuperalgebra_spin_rep T G hP e he.le z)

end XuGap
