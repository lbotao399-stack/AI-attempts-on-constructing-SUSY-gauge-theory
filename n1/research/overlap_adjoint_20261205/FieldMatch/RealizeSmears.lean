import ChartIntegral

/-!
# The entire family of real smears and its fixed chart readings
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {e : ℝ}

theorem compact_orbit (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (he : 0 < e) (v : V) {f : Hook.S} (hf : HasCompactSupport f.val) (x y : H) :
    ⟪x,(∫ t, f.val t • (m.tr e).orbit (chartRead C e v) t) y⟫_ℂ =
      ⟪q.cut.core he.le x,D1.tested (sameFields same F) (encode f) v
        (q.cut.core he.le y)⟫_ℂ := by
  have hi : Integrable (fun t => f.val t • (m.tr e).orbit (chartRead C e v) t) :=
    ((hookTests.smooth f).continuous.smul
      ((m.tr e).differentiable (chartRead C e v)).continuous).integrable_of_hasCompactSupport
        hf.smul_right
  rw [tested_integral q same split hf,ContinuousLinearMap.integral_apply hi,
    ← integral_inner (hi.apply_continuousLinearMap y)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    matrix_read q same C he]
  rfl

def chartSmears (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (a : Continuum.Packet) (he : 0 < e) :
    D1.RealSmears (sameFields same F) q.cut he.le where
  trans := m.tr e
  dual := tr_left_star g he
  left i x := (charge_motion q he i x).1.symm
  right i x := (charge_motion q he i x).2.symm
  read := chartRead C e
  derivative := chart_derivative q same C he
  moll := a.p
  test n := encode (a.probe hookTests n)
  form n v x y := by
    rw [a.integrate hookTests]
    exact compact_orbit q same split he v (f := a.probe hookTests n)
      (a.valid hookTests n) x y

theorem chart_smears (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (a : Continuum.Packet) (he : 0 < e) :
    (chartSmears q same split a he).trans = m.tr e ∧
    (chartSmears q same split a he).read = chartRead C e ∧
    ∀ n, (chartSmears q same split a he).test n = encode (a.probe hookTests n) :=
  ⟨rfl,rfl,fun _ => rfl⟩

#print axioms XuGap.EnergyUnits.compact_orbit
#print axioms XuGap.EnergyUnits.chart_smears
end EnergyUnits
end XuGap
