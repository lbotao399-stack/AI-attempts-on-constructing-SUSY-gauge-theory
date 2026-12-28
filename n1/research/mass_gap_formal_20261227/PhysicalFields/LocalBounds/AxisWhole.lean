import LocalBounds.OrderedLocal
import LocalBounds.WeylLaw
import LocalBounds.NearBoost
/-! Weyl weights and time mollification for one normalized axis at the origin. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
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

open UniformGradient


theorem Compose.axis_dotted (law : dottedLaw q T) {z : Z} (hz : direction z 0 = 1) :
    actionWeight (fun n e => T (spinBoost n e)) (rayAxis z) (1/2)
      (rayOp q z).dagger.act := by
  rw [ray_dagger]
  intro e he u v hu
  let G := spinBoost (rayAxis z) e
  have h := law G z u v hu
  let y := pullSpinor G z
  have ey : packetWeight (1/2) e • y = z := boost_eigenline hz he.1
  change T G (spinCharge q.physical z u) =
    packetWeight (1/2) e • (spinCharge q.physical z v : H)
  rw [h,← map_smul]
  apply congrArg (T G)
  have c := congrArg (spinCharge q.physical) ey
  rw [dotted_scale] at c
  exact congrArg Subtype.val (DFunLike.congr_fun c.symm u)

include unit mul strong motion in
theorem Compose.axis_weyl (law : dottedLaw q T) {z : Z} (hz : direction z 0 = 1) :
    rayWeightLaw q T (rayAxis z) z := by
  obtain ⟨X,ms,μ,S,action⟩ := translation_model g q.positive
  let B := spinBoosts action T unit mul strong motion
  have h := axis_dotted q T law hz
  have k := adjoint_weight s (rayOp q z).dagger
    (fun e he v => boost_domain g B action (ray_axis_unit hz) he.1 v) h
  rw [Ops.involution] at k
  exact ⟨k,h⟩


section Origin
variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

theorem Compose.origin_poly (ha : F.parity a = false) (i : ℕ) :
    LinePoly F g pos (diamond 0 1) false (siteRead g pos (F.point a) i 0) := by
  rw [← ha]
  refine LinePoly.read a 0 (siteTest i) ?_
  simpa using site_inside 0 (R:=0) (by simp [show space 0 = 0 by rfl]) i

include unit mul strong motion in
theorem Compose.origin_boost (hn : ‖n‖ = 1) (P : Point s)
    (wt : spinWeight T n j P) :
    wordBoost T n j (fun k => siteRead g pos P k 0) := by
  intro e he u v u' v' hu hv
  obtain ⟨h,U,hU⟩ := boost_core g pos T unit mul strong motion hn he.1
  have eu : u' = U u := Subtype.ext (hu.symm.trans (hU _))
  have ev : v' = U v := Subtype.ext (hv.symm.trans (hU _))
  rw [eu,ev]
  let X := fun k => siteRead g pos P k 0
  let Y := fun k => packetWeight j e • pullOp U (X k)
  have hz := vanish_form m (P:=fun k => lineError k (X k) (Y k))
    (Eventually.of_forall fun k => line_error_cost (g:=g) (site_curve g pos P _ k)
      (tilted_site g pos T motion P wt he (map_zero (spinTest (spinBoost n e))) h hU k)) width_zero u v
  refine hz.congr fun k => ?_
  change ((2:ℂ)^k)⁻¹ * ⟪u,(2:ℂ)^k • ((X k).act v - packetWeight j e •
    (pullOp U (X k)).act v)⟫_ℂ = _
  rw [inner_smul_right,inv_mul_cancel_left₀ (pow_ne_zero k (by norm_num : (2:ℂ) ≠ 0)),
    inner_sub_right,inner_smul_right,pull_form]


end Origin

#print axioms XuGap.Compose.axis_dotted
#print axioms XuGap.Compose.axis_weyl
#print axioms XuGap.Compose.origin_poly
#print axioms XuGap.Compose.origin_boost
end XuGap
