import XuGap.OddPhysical
import XuGap.OddBoost

/-!
# Compressing the full odd column and undoing its time smear
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι) (e : GapScale) {r : ℝ}
    (b : ContDiffBump (0:Spatial)) (u : ShortSeed r) (i : ι)

variable (f : ContDiffBump (0:ℝ))
theorem LiftCuts.integral {V : H →L[ℂ] H} {Ω : H} {Y : ℕ → H →L[ℂ] H}
    {m : ℕ} {C : ℝ} (p : LiftCuts V Ω) (h : LiftGrowth V Y m C) :
    V * p.column h (timeBump f) = ∫ t, f.normed volume t •
      (p.forward.U t * Y 0 * p.backward.U t) := by
  let A := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) V
  rw [p.read h,p.term h]
  change A _ = _
  rw [← A.integral_comp_comm (p.integrable h _ 0)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  change (f.normed volume t : ℂ) • (V * p.block Y 0 t) = _
  rw [Complex.coe_smul,p.first h]
  rfl

omit [CompleteSpace H] in
theorem JointSpectrum.clock_transport (S : JointSpectrum H) (t : ℝ) (x : Momentum)
    (A : H →L[ℂ] H) :
    S.transport x (clockMotion S (scaledClock e 0) (scaledClock e 0) A t) =
      clockMotion S (scaledClock e 0) (scaledClock e 0) (S.transport x A) t := by
  have h (s : ℝ) (z : Momentum) : Commute (S.move z) ((scaledClock e 0).group S s) :=
    S.borel_commute (translationWave_bounded _) ((scaledClock e 0).phase_bounded s)
  simp only [S.transport_apply,clockMotion]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,(h t x).eq]
  simp only [mul_assoc,(h (-t) (-x)).eq]

def ContinuumSector.oddPoint (x : Spatial) :=
  S.transport (oddPlace e x) (sliceOrigin (originOp (X.fields.form i)) e 0)

theorem ContinuumSector.odd_point_cont : Continuous (X.oddPoint e i) := by
  let Y := sliceOrigin (originOp (X.fields.form i)) e 0
  have h : compressed (S.cut e) Y = Y := (sliceOrigin_growth S e (X.fields.form i)).low
  have hc := (S.moving_regular Y e.property.1.le 1).cont.comp (oddPlace_cont e)
  simpa only [Function.comp_def,JointSpectrum.moving,one_smul,h] using hc

theorem ContinuumSector.odd_average_identity (x : Spatial) :
    S.cut e * X.oddAt e i (timeBump f) x =
      ∫ t, f.normed volume t • clockMotion S (scaledClock e 0) (scaledClock e 0)
        (X.oddPoint e i x) t := by
  let z := oddPlace e x
  let Y := sliceOrigin (originOp (X.fields.form i)) e 0
  have h : Commute (S.cut e) (S.move z) := (S.U_cut _ _).symm
  have hp : S.cut e * X.oddAt e i (timeBump f) x =
      S.transport z (S.cut e * X.oddColumn e i (timeBump f)) := by
    change S.cut e * S.transport z _ = _
    rw [S.transport_apply,S.transport_apply,← mul_assoc,← mul_assoc,h.eq]
    simp only [mul_assoc]
  rw [hp,ContinuumSector.oddColumn,LiftCuts.integral]
  change S.transport z (∫ t, f.normed volume t •
    clockMotion S (scaledClock e 0) (scaledClock e 0) Y t) = _
  rw [← (S.transport z).integral_comp_comm (timeAverage_integrable f (clockMotion_cont _ _ _ _))]
  apply integral_congr_ae
  filter_upwards with t
  rw [(S.transport z).map_smul_of_tower (f.normed volume t),S.clock_transport]
  rfl

#print axioms XuGap.LiftCuts.integral
#print axioms XuGap.JointSpectrum.clock_transport
#print axioms XuGap.ContinuumSector.odd_point_cont
#print axioms XuGap.ContinuumSector.odd_average_identity

end XuGap
