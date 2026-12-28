import LocalBounds.RayAlgebra
import LocalBounds.SiteEstimates

/-!
The reader in EvenPatch is linear on all functions. Extend the
concrete Fourier reader algebraically, but evaluate it only at the
compact smooth transfers where it has its original value.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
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

def Compose.compactProfiles : Submodule ℂ (Momentum → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' h k := ⟨h.1.add k.1,h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  smul_mem' _ _ h := ⟨contDiff_const.mul h.1,h.2.mul_left⟩

theorem Compose.transfer_extension (m : Motion s) (e : ℝ) (Y : Op H) :
    ∃ L : (Momentum → ℂ) →ₗ[ℂ] Op H, ∀ f : CompactTransfer,
      L f.f = operatorTest m e f Y := by
  let c (f : compactProfiles) : CompactTransfer := ⟨f.val,f.property.1,f.property.2⟩
  let U := operatorOrbit m
  let K : compactProfiles →ₗ[ℂ] Op H :=
    { toFun := fun f => U.read e (c f) Y
      map_add' := fun f g => U.add_test e (f := c (f+g)) (g := c f) (h := c g) (fun _ => rfl) Y
      map_smul' := fun z f => U.smul_test e (f := c (z • f)) (g := c f) z (fun _ => rfl) Y }
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (p := compactProfiles) (V' := Op H) K
  refine ⟨L,?_⟩
  intro f
  exact LinearMap.congr_fun hL (⟨f.f,f.smooth,f.compact⟩ : compactProfiles)

def Compose.transferLine (m : Motion s) (e : ℝ) (Y : Op H) :
    (Momentum → ℂ) →ₗ[ℂ] Op H := (transfer_extension m e Y).choose

theorem Compose.transfer_line (m : Motion s) (e : ℝ) (Y : Op H) (f : CompactTransfer) :
    transferLine m e Y f.f = operatorTest m e f Y :=
  (transfer_extension m e Y).choose_spec f

def Compose.rayCoordinate (z : Z) : Momentum →L[ℝ] ℝ :=
  innerSL ℝ (coordinates.symm (direction z))

theorem Compose.ray_coordinate (z : Z) (k : Momentum) :
    (rayCoordinate z k : ℂ) = ray z k := (ray_pairing z k).symm

theorem Compose.transfer_derivative (g : Generators m) (he : 0 < e)
    (z : Z) (Y : Op H) (f : CompactTransfer) :
    partialSum g he.le (rayWeights z) (operatorTest m e f Y) =
      Complex.I • transferLine m e Y (fun k => f.f k * (rayCoordinate z k : ℂ)) := by
  rw [tested_partial g he,← transfer_line,← map_smul]
  apply congrArg (transferLine m e Y)
  funext k
  rw [Pi.smul_apply,smul_eq_mul,ray_coordinate]
  change f.f k * (Complex.I * ray z k) = _
  ring

theorem Compose.partial_vacuum (q : Charges g φ) (he : 0 ≤ e) (z : Z) (Y : Op H) :
    partialSum g he (rayWeights z) Y s.Ω =
      Complex.I • (vectorGenerator q.physical (direction z) (q.cut.core he (Y s.Ω)) : H) := by
  simp only [partialSum,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,right_vacuum g he,
    map_zero,sub_zero,vectorGenerator,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((direction z i : ℂ) * Complex.I) • s.right he (g.π i) (Y s.Ω) =
    Complex.I • ((direction z i : ℂ) • s.right he (g.π i) (Y s.Ω))
  rw [smul_smul,mul_comm]

theorem Compose.vacuum_translate (q : Charges g φ) {z : Z} (hz : det z (perp z) = 1)
    (he : 0 < e) (Y : Op H) (f : CompactTransfer) :
    (bispinor (rayAlgebra q.physical hz).P 0 0
      (q.cut.core he.le (transferLine m e Y f.f s.Ω)) : H) =
    transferLine m e Y (fun k => f.f k * (rayCoordinate z k : ℂ)) s.Ω := by
  apply smul_right_injective H Complex.I_ne_zero
  dsimp only
  rw [ray_translation,transfer_line,← partial_vacuum q he.le z,transfer_derivative g he,
    ContinuousLinearMap.smul_apply]

#print axioms XuGap.Compose.transfer_extension
#print axioms XuGap.Compose.transfer_line
#print axioms XuGap.Compose.ray_coordinate
#print axioms XuGap.Compose.transfer_derivative
#print axioms XuGap.Compose.partial_vacuum
#print axioms XuGap.Compose.vacuum_translate
end XuGap
