import RadialProducts

/-!
# The two independent components of the positive-time odd radial field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v : ℂ} {U T : V}

open UniformGradient
variable {φ one : V} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

theorem wilson_oneForm (F : PointMultiplet Z₀.fields.susy V τ) (w : Momentum) (z : Z) :
    F.oneForm w (components z) = z.1 • F.oneForm w (components (1,0)) +
      z.2 • F.oneForm w (components (0,1)) := by
  let f := fun i => (-1/(2*F.cX)) • F.bar i (directionRead w (fun j => F.J j.1 j.2))
  change spinEval (components z) f = z.1 • spinEval (components (1,0)) f +
    z.2 • spinEval (components (0,1)) f
  simp [spinEval,components]

theorem wilson_middle (C : MultipletChart Z₀ F) (φ v₀ v₁ : V)
    (z : Z) (a : FourMomentum) (ha : a.1 ≠ 0) (d : ℝ) :
    sep_order C a d (z.1 • v₀ + z.2 • v₁) φ - sep_order C a d φ (z.1 • v₀ + z.2 • v₁) =
      z.1 • (sep_order C a d v₀ φ - sep_order C a d φ v₀) +
      z.2 • (sep_order C a d v₁ φ - sep_order C a d φ v₁) := by
  have cross (v : V) := (cross_limit C v φ a ha d).sub (cross_limit C φ v a ha d)
  apply tendsto_nhds_unique (cross (z.1 • v₀ + z.2 • v₁))
  refine (((cross v₀).const_smul z.1).add ((cross v₁).const_smul z.2)).congr fun e => ?_
  simp only [cross_expansion,map_add,map_smul,Pi.add_apply,Pi.smul_apply,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc]
  module

theorem wilson_radial (C : MultipletChart Z₀ F) (φ : V) (w : Momentum) (d t : ℝ)
    (z : Z) {u : Momentum} (hu : 0 < u 0) :
    radialN C φ z w d t u = z.1 • radialN C φ (1,0) w d t u +
      z.2 • radialN C φ (0,1) w d t u := by
  have hp : (ordered_coordinates t u).1 ≠ 0 := by
    rw [ordered_components]
    exact (mul_pos (Real.exp_pos _) hu).ne'
  unfold radialN site_N
  simp only [columns_bar]
  rw [wilson_oneForm F w z,wilson_middle C φ _ _ z _ hp d,smul_add,
    smul_comm _ z.1,smul_comm _ z.2]

def wilsonPath (w : Momentum) (a : ℝ) : Momentum :=
  w + a • EuclideanSpace.single (0 : Fin 4) (1:ℝ)

theorem wilson_path (w : Momentum) :
    Tendsto (wilsonPath w) (𝓝[>] (0:ℝ)) (𝓝 w) := by
  have h : Continuous (wilsonPath w) := by unfold wilsonPath; fun_prop
  simpa [wilsonPath] using h.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0) |>.tendsto

theorem wilson_positive (hw : w 0 = 0) :
    ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < wilsonPath w a 0 := by
  filter_upwards [self_mem_nhdsWithin] with a ha
  simpa [wilsonPath,hw,EuclideanSpace.single_apply] using (show 0 < a from ha)

def wilsonN (C : MultipletChart Z₀ F) (φ : V) (z : Z) (w : Momentum) (t d : ℝ) : Op H :=
  limUnder (𝓝[>] (0:ℝ)) (fun a => radialN C φ z w d t (wilsonPath w a))

def wilsonM (C : MultipletChart Z₀ F) (R : SpinSlots 1 5 →ₗ[ℂ] V)
    (φ : V) (z : Z) (w : Momentum) (t d : ℝ) : Op H :=
  limUnder (𝓝[>] (0:ℝ)) (fun a => radialM C R φ z w d t (wilsonPath w a))

#print axioms XuGap.EnergyUnits.wilson_oneForm
#print axioms XuGap.EnergyUnits.wilson_middle
#print axioms XuGap.EnergyUnits.wilson_radial
#print axioms XuGap.EnergyUnits.wilson_path
#print axioms XuGap.EnergyUnits.wilson_positive

end EnergyUnits
end XuGap
