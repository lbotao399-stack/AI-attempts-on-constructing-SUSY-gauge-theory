import LocalBounds.SmoothSites

/-!
# Restoring the constant for the inward derivative

Inward transport acts on the full S, not on the fluctuation. A single
real parameter represents the constant with zero velocity. This gives
a genuine orbit pairing on the enlarged test space.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def Compose.plusConstant (L : B →ₗ[ℝ] Ops D) (c : ℂ) : (B × ℝ) →ₗ[ℝ] Ops D :=
  L.comp (LinearMap.fst ℝ B ℝ) + (LinearMap.snd ℝ B ℝ).smulRight (c • (1 : Ops D))

omit [CompleteSpace H] in
theorem Compose.plus_weak {L : B →ₗ[ℝ] Ops D} (h : weakFamily L) (c : ℂ) :
    weakFamily (plusConstant L c) := by
  intro u v
  let y : H := ((c • (1 : Ops D)).act v : H)
  change Continuous fun f : B × ℝ => ⟪(u:H),((L f.1).act v : H) + f.2 • y⟫_ℂ
  simp only [inner_add_right]
  exact ((h u v).comp continuous_fst).add
    (continuous_const.inner (continuous_snd.smul continuous_const))

def Compose.plusOrbit {T : Ops D} {A : ℝ → Ops D} (X : TestOrbit T A B)
    (c : ℂ) : TestOrbit T (fun t => A t + c • 1) (B × ℝ) where
  test t := (X.test t,1)
  speed t := (X.speed t,0)
  field := plusConstant X.field c
  smooth t := (X.smooth t).prodMk (hasDerivAt_const t (1:ℝ))
  value t := by
    change X.field (X.test t) + (1:ℝ) • (c • (1 : Ops D)) = _
    rw [one_smul,X.value]
  covariance t := by
    change X.field (X.speed t) + (0:ℝ) • (c • (1 : Ops D)) = _
    rw [zero_smul,add_zero,X.covariance,map_add,map_smul,translationAction_one,
      smul_zero,add_zero]

omit [CompleteSpace H] in
theorem Compose.orbit_plus {T : Ops D} {A : ℝ → Ops D} (h : weakOrbit B T A) (c : ℂ) :
    weakOrbit (B × ℝ) T (fun t => A t + c • 1) := by
  obtain ⟨X,hX⟩ := h
  exact ⟨plusOrbit X c,plus_weak hX c⟩

omit [CompleteSpace H] in
theorem Compose.curve_extend {A : ℝ → Ops D} (h : weakCurve B A) :
    weakCurve (B × ℝ) A := by
  obtain ⟨L,f,hL,hf,eq⟩ := h
  refine ⟨plusConstant L 0,fun t => (f t,0),plus_weak hL 0,
    hf.prodMk continuous_const,?_⟩
  intro t
  change L (f t) + (0:ℝ) • ((0:ℂ) • (1 : Ops D)) = _
  rw [zero_smul,add_zero,eq]

theorem Compose.full_orbit {X : ℝ → physicalSite q z w} (h : weakSite B v X) :
    weakSite (B × ℝ) 0 X := by
  have a := orbit_plus h.1 0
  have b := orbit_plus h.2.1 v
  simp only [zero_smul,add_zero] at a
  simp only [SeparatedSite.center,sub_add_cancel] at b
  refine ⟨a,?_,curve_extend h.2.2.1,curve_extend h.2.2.2⟩
  have eq : (fun t => ((X t).center 0).s) = (fun t => (X t).s) := by
    funext t
    change (X t).s - (0:ℂ) • (1 : Ops D) = (X t).s
    rw [zero_smul]
    exact sub_zero (X t).s
  rw [eq]
  exact b

#print axioms XuGap.Compose.plus_weak
#print axioms XuGap.Compose.orbit_plus
#print axioms XuGap.Compose.curve_extend
#print axioms XuGap.Compose.full_orbit
end XuGap
