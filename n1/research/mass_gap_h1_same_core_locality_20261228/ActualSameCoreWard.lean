import XuGap.ActualWardPairWeakVariation
import XuGap.ActualLocalReadingOfCore
import XuGap.ActualSameCoreGeometry
import XuGap.ActualShiftCoreAlgebra
import XuGap.ActualMeasurementOrbit
import XuGap.ActualSmoothedGraphShift
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (grade : Grading T.resolution.smooth)
variable (r : ℝ) (hr : 0<r) (f : ShortSeed (1/16))
variable (F Fadj : Module.End ℂ T.resolution.smooth)
variable (hF : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(Fadj y:H)⟫_ℂ)
variable (regF : EnergyRegular (actualN T) F) (regG : EnergyRegular (actualN T) Fadj)
variable (hP : ∀ j, IsTranslationGenerator T j (G.P j))
variable (hSpin : ∀ x z v, G.spin z (T.translate x v)=T.translate x (G.spin z v))
variable (hGrade : ∀ x v, grade.core (T.translate x v)=T.translate x (grade.core v))
variable (p : Bool)
variable (hPar : grade.core*F=if p then -(F*grade.core) else F*grade.core)
variable (hParG : grade.core*Fadj=if p then -(Fadj*grade.core) else Fadj*grade.core)

def actualSameCoreSign (p : Bool) : ℂ := if p then -1 else 1

theorem actualSameCoreSign_sq (p : Bool) : actualSameCoreSign p*actualSameCoreSign p=1 := by
  cases p <;> simp [actualSameCoreSign]

def ActualSameCoreLocality : Prop :=
  ∀ x y : Momentum, apart (closedBall x r) (closedBall y r) →
    T.shiftCore y F*T.shiftCore x F=actualSameCoreSign p • (T.shiftCore x F*T.shiftCore y F) ∧
    T.shiftCore y F*T.shiftCore x Fadj=actualSameCoreSign p • (T.shiftCore x Fadj*T.shiftCore y F) ∧
    ∀ z : ℂ, Commute (gradedAction (G.spin z) p (T.shiftCore y F)) (T.shiftCore x F) ∧
      Commute (gradedAction (G.spin z) p (T.shiftCore y F)) (T.shiftCore x Fadj)

def actualSameCoreReading (t : ℝ) (ht : 0<t) : LocalReading G grade r (actualSlopeCost f.f) :=
  actualLocalReadingOfCore T grade G (actualSuperalgebra_energy T G hP) r t hr ht f.f f.real f.norm
    F Fadj hF regF regG (actualSameCoreSign p) (actualSameCoreSign_sq p)
    (by
      cases p
      · change grade.core*F=(1:ℂ) • (F*grade.core)
        rw [one_smul]
        exact hPar
      · change grade.core*F=(-1:ℂ) • (F*grade.core)
        calc
          _ = -(F*grade.core) := hPar
          _ = (-1:ℂ) • (F*grade.core) := by
            apply LinearMap.ext
            intro u
            rw [LinearMap.neg_apply,LinearMap.smul_apply]
            exact (neg_one_smul ℂ ((F*grade.core) u)).symm)
    (by
      cases p
      · change grade.core*Fadj=(1:ℂ) • (Fadj*grade.core)
        rw [one_smul]
        exact hParG
      · change grade.core*Fadj=(-1:ℂ) • (Fadj*grade.core)
        calc
          _ = -(Fadj*grade.core) := hParG
          _ = (-1:ℂ) • (Fadj*grade.core) := by
            apply LinearMap.ext
            intro u
            rw [LinearMap.neg_apply,LinearMap.smul_apply]
            exact (neg_one_smul ℂ ((Fadj*grade.core) u)).symm) hGrade

theorem actualSameCoreReading_op (t : ℝ) (ht : 0<t) :
    (actualSameCoreReading T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht).op =
      T.average r ((actualFieldGraph T.resolution.smooth F Fadj T.resolution.dense hF).effect t) f.f := rfl

include hSpin in
theorem actualSameCoreWard (hLocal : ActualSameCoreLocality T G r F Fadj p)
    (t : ℝ) (ht : 0<t) (z : ℂ) (x y : Momentum)
    (hxy : apart (closedBall x (4*r)) (closedBall y (4*r))) :
    let A := actualSameCoreReading T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht
    WardPair
      (actualReadAt T G grade (fun x v => actualGenerator_translate T (hP 0) x v)
        (fun x v => by rw [actualSuperalgebra_shiftEnergy T G hP,actualN_translate T]) hGrade A x)
      (actualReadAt T G grade (fun x v => actualGenerator_translate T (hP 0) x v)
        (fun x v => by rw [actualSuperalgebra_shiftEnergy T G hP,actualN_translate T]) hGrade A y) z := by
  let A := actualSameCoreReading T G grade r hr f F Fadj hF regF regG hP hGrade p hPar hParG t ht
  let X := actualShiftedPairOfCore T F Fadj hF regF regG x
  let Y := actualShiftedPairOfCore T F Fadj hF regF regG y
  let Z (b : ℝ) := actualShiftedPairOfCore T Y.act Y.adj Y.formal Y.regular Y.adjRegular ((b*r) • axis 0)
  have hA : (actualReadAt T G grade (fun x v => actualGenerator_translate T (hP 0) x v)
      (fun x v => by rw [actualSuperalgebra_shiftEnergy T G hP,actualN_translate T]) hGrade A x).op =
      T.average r ((actualFieldGraph T.resolution.smooth X.act X.adj T.resolution.dense X.formal).effect t) f.f := by
    change T.transport x A.op=_
    rw [actualSameCoreReading_op]
    exact actualSmoothedGraph_shift T x r t f.f F Fadj X.act X.adj hF X.formal X.forward X.back
  have hB : (actualReadAt T G grade (fun x v => actualGenerator_translate T (hP 0) x v)
      (fun x v => by rw [actualSuperalgebra_shiftEnergy T G hP,actualN_translate T]) hGrade A y).op =
      T.average r ((actualFieldGraph T.resolution.smooth Y.act Y.adj T.resolution.dense Y.formal).effect t) f.f := by
    change T.transport y A.op=_
    rw [actualSameCoreReading_op]
    exact actualSmoothedGraph_shift T y r t f.f F Fadj Y.act Y.adj hF Y.formal Y.forward Y.back
  apply actualWardPair_ofSmoothedSupport_weakVariation T G grade _ _ z hP r t t hr ht ht f.f f.f f.real
    X.act X.adj Y.act Y.adj X.formal Y.formal X.regular X.adjRegular hA hB Z
  · intro b hb
    let Q := G.spin z
    let Vadj := ((if p then 1 else -1) : ℂ) • gradedAction Q p (Z b).adj
    have hV : ∀ u v : T.resolution.smooth,
        ⟪(gradedAction Q p (Z b).act u:H),(v:H)⟫_ℂ=⟪(u:H),(Vadj v:H)⟫_ℂ :=
      actualGradedVariation_formal T Q (Z b).act (Z b).adj (G.spin_hermitian z) (Z b).formal p
    have hVsm : SmoothSmear (actualN T) (gradedAction Q p (Z b).act) :=
      actualGradedVariation_smear T Q (Z b).act (actualSuperalgebra_spin_order T G hP z)
        (actualSuperalgebra_spin_energy_commute T G hP z) (Z b).regular p
    refine ⟨p,actualSameCoreSign p,1,Vadj,?_,actualSameCoreSign_sq p,one_mul _,hV,?_,?_⟩
    · change grade.core*T.shiftCore ((b*r) • axis 0) (T.shiftCore y F)=_
      apply actualShiftCore_grade T _ _ p hGrade
      exact actualShiftCore_grade T _ _ p hGrade hPar y
    · intro a ha
      let W := actualShiftedPairOfCore T (Z b).act (Z b).adj (Z b).formal (Z b).regular (Z b).adjRegular (-((a*r) • axis 0))
      refine ⟨W,?_⟩
      have hW : W.act=T.shiftCore (y+((b*r) • axis 0)-((a*r) • axis 0)) F := by
        change T.shiftCore (-((a*r) • axis 0)) (T.shiftCore ((b*r) • axis 0) (T.shiftCore y F))=_
        rw [actualShiftCore_add,actualShiftCore_add]
        congr 1
        abel
      rw [hW]
      exact ⟨(hLocal x _ (actualSameCore_remote_apart f hr hxy ha hb)).1,
        (hLocal x _ (actualSameCore_remote_apart f hr hxy ha hb)).2.1⟩
    · intro a ha
      let W := actualShiftedSmoothPairOfCore T (gradedAction Q p (Z b).act) Vadj hV hVsm (-((a*r) • axis 0))
      refine ⟨W,?_⟩
      have hW : W.act=gradedAction Q p (T.shiftCore (y+((b*r) • axis 0)-((a*r) • axis 0)) F) := by
        change T.shiftCore (-((a*r) • axis 0)) (gradedAction Q p (T.shiftCore ((b*r) • axis 0) (T.shiftCore y F)))=_
        rw [← actualShiftCore_gradedAny T Q _ (fun x v => hSpin x z v),actualShiftCore_add,actualShiftCore_add]
        congr 2
        abel
      rw [hW,one_smul,one_smul]
      exact ⟨(hLocal x _ (actualSameCore_remote_apart f hr hxy ha hb)).2.2 z |>.1.eq,
        (hLocal x _ (actualSameCore_remote_apart f hr hxy ha hb)).2.2 z |>.2.eq⟩
  · intro j
    filter_upwards [actualSameCore_near_apart f hr hxy j] with τ hτ
    intro a b ha hb
    let V := actualShiftedPairOfCore T X.act X.adj X.formal X.regular X.adjRegular
      ((τ • axis j)+((a*r) • axis 0))
    refine ⟨V,Z b,actualSameCoreSign p,actualSameCoreSign_sq p,?_⟩
    have hV : V.act=T.shiftCore (x+(τ • axis j+((a*r) • axis 0))) F := by
      change T.shiftCore (τ • axis j+((a*r) • axis 0)) (T.shiftCore x F)=_
      rw [actualShiftCore_add,add_comm]
    have hVa : V.adj=T.shiftCore (x+(τ • axis j+((a*r) • axis 0))) Fadj := by
      change T.shiftCore (τ • axis j+((a*r) • axis 0)) (T.shiftCore x Fadj)=_
      rw [actualShiftCore_add,add_comm]
    have hZ : (Z b).act=T.shiftCore (y+((b*r) • axis 0)) F := by
      change T.shiftCore ((b*r) • axis 0) (T.shiftCore y F)=_
      rw [actualShiftCore_add,add_comm]
    rw [hV,hVa,hZ]
    exact ⟨(hLocal _ _ (hτ a b ha hb)).1,(hLocal _ _ (hτ a b ha hb)).2.1⟩

#print axioms XuGap.actualSameCoreSign_sq
#print axioms XuGap.actualSameCoreReading
#print axioms XuGap.actualSameCoreReading_op
#print axioms XuGap.actualSameCoreWard
end XuGap
