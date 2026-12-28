import LocalBounds.TransferExtension
import LocalBounds.BoostCover
/-! A single bilinear extension for every component. Its only evaluations here
are smooth compact transfers of the original orbit on the indicated band. -/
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


theorem Compose.operator_extension (m : Motion s) (e : ℝ) :
    ∃ L : BoostCover.Profile →ₗ[ℂ] Op H →ₗ[ℂ] Op H,
      ∀ f : CompactTransfer, L f.f = (operatorOrbit m).read e f := by
  let c (f : compactProfiles) : CompactTransfer := ⟨f.val,f.property.1,f.property.2⟩
  let U := operatorOrbit m
  let K : compactProfiles →ₗ[ℂ] Op H →ₗ[ℂ] Op H :=
    { toFun := fun f => U.read e (c f)
      map_add' := fun f g => LinearMap.ext fun Y =>
        U.add_test e (f := c (f+g)) (g := c f) (h := c g) (fun _ => rfl) Y
      map_smul' := fun z f => LinearMap.ext fun Y =>
        U.smul_test e (f := c (z • f)) (g := c f) z (fun _ => rfl) Y }
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (p := compactProfiles)
    (V' := Op H →ₗ[ℂ] Op H) K
  exact ⟨L,fun f => LinearMap.congr_fun hL (⟨f.f,f.smooth,f.compact⟩ : compactProfiles)⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ j : ℝ}

def Compose.angularRead (m : Motion s) (read : ℝ → V →ₗ[ℂ] Op H) :
    V →ₗ[ℂ] BoostCover.Read H :=
  LinearMap.pi fun e => (operator_extension m e).choose.flip.comp (read e)

theorem Compose.angular_read (m : Motion s) (read : ℝ → V →ₗ[ℂ] Op H) (x : V)
    (he : 0 < e) (hr : 0 < ρ) (f : CompactTransfer) :
    angularRead m read x e (BoostCover.scale f.f (e*ρ)) =
      operatorTest m e (atScale f e ρ) (read e x) := by
  have eq : BoostCover.scale f.f (e*ρ) = (atScale f e ρ).f := by
    funext k
    change f.f ((e*ρ)⁻¹ • k) = f.f ((ratio e ρ)⁻¹ • k)
    rw [ratio_eq he hr]
  rw [eq]
  exact LinearMap.congr_fun ((operator_extension m e).choose_spec (atScale f e ρ)) (read e x)

theorem Compose.angular_bound_iff (m : Motion s) (read : ℝ → V →ₗ[ℂ] Op H)
    (x : V) (j : ℝ) (f : CompactTransfer) :
    BoostCover.Bound j false (angularRead m read x) f.f ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
        ‖operatorTest m e (atScale f e ρ) (read e x)‖ ≤ K * e^(j+1) * Real.sqrt ρ := by
  constructor
  · rintro ⟨K,hK,b⟩
    refine ⟨K,hK,fun e he r hr => ?_⟩
    have h := b e he.1 he.2 r hr
    rwa [angular_read m read x he.1 hr,BoostCover.factor,if_neg (by decide),mul_one,← mul_assoc] at h
  · rintro ⟨K,hK,b⟩
    refine ⟨K,hK,fun e he hu r hr => ?_⟩
    rw [angular_read m read x he hr,BoostCover.factor,if_neg (by decide),mul_one,← mul_assoc]
    exact b e ⟨he,hu⟩ r hr

#print axioms XuGap.Compose.operator_extension
#print axioms XuGap.Compose.angular_read
#print axioms XuGap.Compose.angular_bound_iff
end XuGap
