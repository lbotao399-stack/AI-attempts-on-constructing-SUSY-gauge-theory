import LocalBounds.ComplexTests
import LocalBounds.Unique
import XuGap.LowComponent

/-!
# Equality on each positive energy cut from compact smears

Use the two real parts of the very same complex test. Both coordinate
measures are volume. The point at zero is taken only after compressing.
-/
noncomputable section
open MeasureTheory Filter Topology Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose
open Continuum (Point PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 175000
set_option maxRecDepth 4900

def realTest (f : SpaceTest) (hf : HasCompactSupport ⇑f) (l : ℂ →L[ℝ] ℝ) :
    hookTests.compact := ⟨testPart l f,part_compact l hf⟩

theorem parts_integral (f : SpaceTest) (hf : HasCompactSupport ⇑f)
    (k : Spacetime → ℂ) (hk : Continuous k) :
    (∫ x, f x * k (coordinates x)) =
      (∫ x, (hookTests.val (realTest f hf Complex.reCLM) x : ℂ) * k x) +
      Complex.I * (∫ x, (hookTests.val (realTest f hf Complex.imCLM) x : ℂ) * k x) := by
  have hi (l : ℂ →L[ℝ] ℝ) :
      Integrable (fun x => (hookTests.val (realTest f hf l) x : ℂ) * k x) := by
    have h : HasCompactSupport (hookTests.val (realTest f hf l)) := part_compact l hf
    exact ((Complex.continuous_ofReal.comp (hookTests.smooth (realTest f hf l)).continuous).mul hk).integrable_of_hasCompactSupport
      (h.comp_left (g := Complex.ofReal) (by simp)).mul_right
  rw [← integral_const_mul,← integral_add (hi _) ((hi _).const_mul _)]
  rw [← (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp'
    (fun x => (hookTests.val (realTest f hf Complex.reCLM) x : ℂ) * k x +
      Complex.I * ((hookTests.val (realTest f hf Complex.imCLM) x : ℂ) * k x))]
  apply integral_congr_ae
  filter_upwards with x
  change _ = ((f (coordinates.symm (coordinates x))).re : ℂ) * k (coordinates x) +
    Complex.I * (((f (coordinates.symm (coordinates x))).im : ℂ) * k (coordinates x))
  rw [ContinuousLinearEquiv.symm_apply_apply,← mul_assoc,← add_mul,
    mul_comm Complex.I,Complex.re_add_im]

theorem scalar_integral (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    (∫ x, f x) =
      (∫ x, (hookTests.val (realTest f hf Complex.reCLM) x : ℂ)) +
      Complex.I * (∫ x, (hookTests.val (realTest f hf Complex.imCLM) x : ℂ)) := by
  simpa only [mul_one] using parts_integral f hf (fun _ => 1) continuous_const

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {g : Generators m} {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {a : Λ} {e : ℝ}

theorem weak_compact (a : Λ) (f : hookTests.compact) (x y : D) :
    ⟪x,(P.read g q.positive hookTests a f).act y⟫_ℂ =
      ∫ t, (hookTests.val f t : ℂ) * (P.point a).regular.form (m.move t x) (m.move t y) :=
  Continuum.Chart.spacetime.weak g q.positive (P.point a) (hookTests.schwartz f) x y

theorem compact_block (he : 0 < e) {u : SpaceTest → Module.End ℂ D} {A : H →L[ℂ] H}
    (weak : OriginCompression (s.cut.core he.le) u A)
    (test : ∀ f : SpaceTest, ∀ hf : HasCompactSupport ⇑f,
      u f = (P.read g q.positive hookTests a (realTest f hf Complex.reCLM)).act +
        Complex.I • (P.read g q.positive hookTests a (realTest f hf Complex.imCLM)).act) :
    (P.point a).block e = A := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let X := s.cut.core he.le x
  let Y := s.cut.core he.le y
  let k := fun t => (P.point a).regular.form (m.move t X) (m.move t Y)
  have hk : Continuous k := (P.point a).regular_continuous m X Y
  refine OriginValue.eq (u := fun f => ⟪X,u f Y⟫_ℂ) ⟨fun t => k (coordinates t),
    hk.comp coordinates.continuous,?_,?_⟩ (weak x y) (fun _ _ => rfl)
  · have h (x : D) : m.move 0 x = x := by
      apply Subtype.ext
      change m.U 0 x = (x:H)
      rw [m.zero]
      rfl
    change k (coordinates 0) = _
    rw [map_zero,← (P.point a).regular_block,(P.point a).regular.matrix he]
    unfold k
    rw [h,h]
  intro f hf
  change (∫ t, f t * k (coordinates t)) = ⟪X,u f Y⟫_ℂ
  rw [test f hf,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    weak_compact q,weak_compact q]
  exact parts_integral f hf k hk

#print axioms XuGap.EnergyUnits.parts_integral
#print axioms XuGap.EnergyUnits.scalar_integral
#print axioms XuGap.EnergyUnits.weak_compact
#print axioms XuGap.EnergyUnits.compact_block
end EnergyUnits
end XuGap
