import LocalBounds.OddProfile
import LocalBounds.EvenBox
import LocalBounds.AxisWhole
import LocalBounds.PatchDerivative
/-! Even extremal components on compact angular patches of a shell. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient Displace.Terms
variable {r : ℝ}



variable {z : UniformGradient.Z}

theorem Compose.axis_companion (hz : direction z 0 = 1) :
    det z (perp z) = 1 := by
  have e : det z (perp z) = ray z (UniformGradient.axis 0) := by
    simp [det,perp,ray,symbol,bar,UniformGradient.axis,EuclideanSpace.single_apply]
    ring
  have h := real_pairing z (UniformGradient.axis 0)
  rw [e,h]
  simp [UniformGradient.axis,EuclideanSpace.single_apply,hz]


include unit mul strong motion in
theorem Compose.odd_word_profile (loc : F.Local g q.positive t)
    (h : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) true (P i))
    (hn : ‖n‖ = 1) (wt : spinWeight T n j (limitPoint m h)) (f : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale f e ρ) (wordValue s P e)‖ ≤
        K * (‖packetWeight j e‖ * e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨K,hK,b⟩ := profile_box (limitPoint m h).block hn
    (word_boost_box g q.positive T unit mul strong motion loc h hp hn wt) f
  refine ⟨K,hK,fun e he ρ hρ => ?_⟩
  rw [wordValue,limit_point_value m h he.1]
  exact b e he ρ hρ

include unit mul strong motion in
theorem Compose.even_word_profile (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T) (hz : direction z 0 = 1)
    (h : wholeBounds s P M N) (hp : ∀ i, LinePoly F g q.positive (diamond 0 R) false (P i))
    (wt : wordBoost T (rayAxis z) j P) (f : CompactTransfer)
    (hf : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale f e ρ) (wordValue s P e)‖ ≤
        K * (‖packetWeight j e‖ * e) * Real.sqrt ρ := by
  have b := ray_bounds q (axis_companion hz) h
  have pol := chiral_sequence g q.positive var z hp
  have vs := ray_variations q (axis_companion hz) h
  have hw := word_weight T m h wt
  have w := axis_weyl q T unit mul strong motion law hz
  obtain ⟨K,hK,b₁⟩ := odd_word_profile q T unit mul strong motion loc b.1 pol.1
    (ray_axis_unit hz) (variation_weight vs.1 hw w.1 w.2) (axisInverse f hf)
  obtain ⟨J,hJ,b₂⟩ := odd_word_profile q T unit mul strong motion loc b.2 pol.2
    (ray_axis_unit hz) (variation_weight vs.2 hw w.2 w.1) (axisInverse f hf)
  refine ⟨2*(K+J),by positivity,?_⟩
  intro e he ρ hρ
  apply le_of_mul_le_mul_left _ (mul_pos he.1 hρ)
  exact (patch_word_bound q (axis_companion hz) f hf he.1 hρ h).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (b₁ e he ρ hρ) (b₂ e he ρ hρ))
      (by positivity : 0 ≤ 2 * Real.sqrt e)).trans_eq (even_box_cost he.1 _ _ _ _))


include unit mul strong motion in
theorem Compose.even_profile (loc : F.Local g q.positive t)
    (var : rawVariations F q) (law : dottedLaw q T) (hz : direction z 0 = 1)
    (ha : F.parity a = false) (wt : spinWeight T (rayAxis z) j (F.point a))
    (f : CompactTransfer) (hf : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (atScale f e ρ) ((F.point a).block e)‖ ≤
        K * (‖packetWeight j e‖ * e) * Real.sqrt ρ := by
  obtain ⟨K,hK,b⟩ := even_word_profile q T unit mul strong motion loc var law hz
    (site_whole g q.positive (F.point a) 0) (origin_poly g q.positive ha)
    (origin_boost T unit mul strong motion g q.positive (ray_axis_unit hz) (F.point a) wt) f hf
  refine ⟨K,hK,fun e he ρ hρ => ?_⟩
  have h := site_cut_limit g q.positive (F.point a) he.1 0
  rw [Translations.origin] at h
  have u := b e he ρ hρ
  rw [wordValue,h.limUnder_eq] at u
  exact u

#print axioms XuGap.Compose.axis_companion
#print axioms XuGap.Compose.odd_word_profile
#print axioms XuGap.Compose.even_word_profile
#print axioms XuGap.Compose.even_profile
end XuGap
